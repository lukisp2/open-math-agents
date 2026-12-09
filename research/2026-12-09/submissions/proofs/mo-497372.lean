/- Shorter maintenance of the merged shell counterexample proof by @dzako (PR #161649).
Original source: https://github.com/lefttosolve2/open-math-agents/blob/6b0658b70e2ecb29d81e8b29ceff156f30b508ba/proofs/mo-497372.lean
The independent diagonal-change-of-variables appendix is unused by OMA.disproof. -/
import OMAStatements.S_mo_497372

namespace OMA.ShellExample
open OMA.S_mo_497372 Set MeasureTheory
open scoped BigOperators ContDiff Topology NNReal ENNReal
abbrev V := Vec 2

private def q (z : V) := (z 0)^2 + (z 1)^4
private def ψ (z : V) := 1 - q z
private def coord (z : V) := z 1

private theorem smooth_q : ContDiff ℝ ∞ q := by unfold q; fun_prop
private theorem smooth_ψ : ContDiff ℝ ∞ ψ := contDiff_const.sub smooth_q
private theorem cont_q : Continuous q := smooth_q.continuous
private theorem q_nonneg (z : V) : 0 ≤ q z := by unfold q; positivity
private theorem q_pos {z : V} (h : z ≠ 0) : 0 < q z := by
  by_contra! hn
  apply h
  have eq := le_antisymm hn (q_nonneg z)
  unfold q at eq
  have h₀ : z 0 = 0 := by nlinarith [sq_nonneg (z 0),sq_nonneg ((z 1)^2)]
  have h₁ : z 1 = 0 := by
    rw [h₀] at eq
    simpa using eq
  funext i
  fin_cases i <;> assumption

private theorem inside {z : V} (h : q z ≤ 1/10) : z ∈ disk 2 := by
  unfold q at h
  have y : (z 1)^2 < 1/2 := by
    by_contra! hy
    nlinarith [sq_nonneg (z 0), mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hy]
  simp only [disk,mem_ofPred_eq,Fin.sum_univ_two]
  nlinarith [sq_nonneg ((z 1)^2)]

private theorem ψ_values (z : V) (hz : z ∈ disk 2) (hn : z ≠ 0) : 0 < ψ z ∧ ψ z < 1 := by
  simp only [disk,mem_ofPred_eq,Fin.sum_univ_two] at hz
  have h : (z 1)^2 ≤ 1 := by nlinarith [sq_nonneg (z 0)]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (z 1))
  constructor
  · dsimp [ψ,q]; nlinarith
  · dsimp [ψ]; linarith [q_pos hn]

private theorem mem_shell {τ : ℝ} (hτ : τ ∈ Ioo (9/10:ℝ) 1) (z : V) :
    z ∈ shell ψ τ ↔ (1-τ)/2 < q z ∧ q z < 1-τ := by
  change (_ ∧ τ < 1-q z ∧ 1-q z < _) ↔ _
  constructor
  · rintro ⟨_,a,b⟩; constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨inside (by linarith [hτ.1]),by linarith,by linarith⟩

private def rect (a b c d : ℝ) : Set V := Icc ![a,c] ![b,d]
private theorem rect_mem {a b c d : ℝ} (z : V) :
    z ∈ rect a b c d ↔ (a ≤ z 0 ∧ z 0 ≤ b) ∧ (c ≤ z 1 ∧ z 1 ≤ d) := by
  constructor
  · intro h; exact ⟨⟨h.1 0,h.2 0⟩,h.1 1,h.2 1⟩
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    constructor <;> intro i <;> fin_cases i <;> assumption

private theorem area_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (rect a b c d) = (b-a)*(d-c) := by
  have h : (![a,c]:V) ≤ ![b,d] := by intro i; fin_cases i <;> assumption
  simpa [rect,Measure.real,Fin.prod_univ_two] using Real.volume_Icc_pi_toReal h

private def outer (a : ℝ) := rect (-(a^2)) (a^2) (-a) a
private def upperBox (a : ℝ) := rect (-(a^2)/4) (a^2/4) (7*a/8) (15*a/16)
private def lowerBox (a : ℝ) := rect (-(a^2)/4) (a^2/4) (-15*a/16) (-7*a/8)

private theorem tau_mem {a : ℝ} (ha : 0<a) (hs : a ≤ 1/4) : 1-a^4 ∈ Ioo (9/10:ℝ) 1 := by
  have b := pow_le_pow_left₀ ha.le hs 4
  constructor <;> nlinarith [pow_pos ha 4]

private theorem shell_outer {a : ℝ} (ha : 0<a) (hs : a ≤ 1/4) :
    shell ψ (1-a^4) ⊆ outer a := by
  intro z hz
  have h := ((mem_shell (tau_mem ha hs) z).mp hz).2
  unfold q at h
  have hx : |z 0| ≤ a^2 := by
    by_contra! hn
    have b := pow_lt_pow_left₀ hn (sq_nonneg a) (by decide : 2 ≠ 0)
    rw [sq_abs] at b
    nlinarith [sq_nonneg ((z 1)^2)]
  have hy : |z 1| ≤ a := by
    by_contra! hn
    have b := pow_lt_pow_left₀ hn ha.le (by decide : 4 ≠ 0)
    rw [show |z 1| ^ 4 = (z 1)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]] at b
    nlinarith [sq_nonneg (z 0)]
  exact (rect_mem z).2 ⟨abs_le.mp hx,abs_le.mp hy⟩

private theorem band_subset {a : ℝ} (ha : 0<a) (hs : a ≤ 1/4) (z : V)
    (xb : |z 0| ≤ a^2/4) (yb : 7*a/8 ≤ |z 1|) (yt : |z 1| ≤ 15*a/16) :
    z ∈ shell ψ (1-a^4) := by
  have x := pow_le_pow_left₀ (abs_nonneg _) xb 2
  have y := pow_le_pow_left₀ (by positivity : 0 ≤ 7*a/8) yb 4
  have t := pow_le_pow_left₀ (abs_nonneg _) yt 4
  have ey : |z 1|^4 = (z 1)^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]
  rw [sq_abs] at x
  rw [ey] at y t
  apply (mem_shell (tau_mem ha hs) z).2
  unfold q
  constructor <;> nlinarith [pow_pos ha 4,sq_nonneg (z 0)]

private theorem upper_in {a : ℝ} (ha : 0<a) (hs : a ≤ 1/4) : upperBox a ⊆ shell ψ (1-a^4) := by
  intro z hz
  obtain ⟨⟨l,r⟩,b,t⟩ := (rect_mem z).mp hz
  apply band_subset ha hs z (abs_le.mpr ⟨by linarith,r⟩)
  all_goals rw [abs_of_nonneg (by linarith : 0 ≤ z 1)]; assumption

private theorem lower_in {a : ℝ} (ha : 0<a) (hs : a ≤ 1/4) : lowerBox a ⊆ shell ψ (1-a^4) := by
  intro z hz
  obtain ⟨⟨l,r⟩,b,t⟩ := (rect_mem z).mp hz
  apply band_subset ha hs z (abs_le.mpr ⟨by linarith,r⟩)
  all_goals rw [abs_of_nonpos (by linarith : z 1 ≤ 0)]; linarith

private theorem regular {z : V} (hz : z ≠ 0) : fderiv ℝ ψ z ≠ 0 := by
  have hx := (hasFDerivAt_apply (𝕜:=ℝ) 0 z).pow 2
  have hy := (hasFDerivAt_apply (𝕜:=ℝ) 1 z).pow 4
  have h := ((hx.add hy).const_sub 1).fderiv
  intro e
  change fderiv ℝ (fun z : V => 1 - ((z 0)^2 + (z 1)^4)) z = 0 at e
  change fderiv ℝ ψ z = _ at h
  change fderiv ℝ ψ z = 0 at e
  rw [h] at e
  have h0 := DFunLike.congr_fun e (![1,0]:V)
  have h1 := DFunLike.congr_fun e (![0,1]:V)
  simp at h0 h1
  apply hz
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private theorem geometry {τ : ℝ} (hτ : τ ∈ Ioo (9/10:ℝ) 1) :
    IsConnected (shell ψ τ) ∧ closure (shell ψ τ) ⊆ disk 2 ∧
      ∀ z ∈ frontier (shell ψ τ), fderiv ℝ ψ z ≠ 0 := by
  have ht := hτ.2
  let D := (({0}ᶜ : Set V) ×ˢ Ioo ((1-τ)/2) (1-τ))
  let k (p : V × ℝ) := Real.sqrt (Real.sqrt (p.2 / q p.1))
  let F (p : V × ℝ) : V := ![(k p)^2 * p.1 0, k p * p.1 1]
  have punct : IsConnected ({0}ᶜ : Set V) :=
    isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank
      (by change 1 < Module.finrank ℝ (Fin 2 → ℝ); simp)) 0
  have conn : IsConnected D := punct.prod (isConnected_Ioo (by linarith))
  have hp {p : V × ℝ} (h : p ∈ D) : p.1 ≠ 0 := h.1
  have ck : ContinuousOn k D := ((continuous_snd.continuousOn.div
    (cont_q.comp continuous_fst).continuousOn (fun _ h => (q_pos (hp h)).ne')).sqrt).sqrt
  have cf : ContinuousOn F D := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact (ck.pow 2).mul ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ck.mul ((continuous_apply 1).comp continuous_fst).continuousOn
  have image : F '' D = shell ψ τ := by
    ext z
    constructor
    · rintro ⟨p,hpD,rfl⟩
      have bounds := hpD.2
      have hpos := q_pos (hp hpD)
      have nonneg : 0 ≤ p.2 / q p.1 := div_nonneg (by linarith [bounds.1]) hpos.le
      have kfour : (k p)^4 = p.2 / q p.1 := by
        dsimp [k]; rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt nonneg]
      have e : q (F p) = p.2 := by
        calc
          q (F p) = (k p)^4 * q p.1 := by simp [F,q]; ring
          _ = p.2 := by rw [kfour,div_mul_cancel₀ _ hpos.ne']
      rw [mem_shell hτ,e]
      exact bounds
    · intro hz
      have b := (mem_shell hτ z).mp hz
      have pos : 0 < q z := by linarith [b.1]
      have ne : z ≠ 0 := by rintro rfl; norm_num [q] at pos
      refine ⟨(z,q z),⟨ne,b⟩,?_⟩
      have one : k (z,q z) = 1 := by simp [k,div_self pos.ne']
      funext i
      fin_cases i <;> simp [F,one]
  have closedBounds : closure (shell ψ τ) ⊆ {z | (1-τ)/2 ≤ q z ∧ q z ≤ 1-τ} := by
    apply closure_minimal
    · intro z hz
      have b := (mem_shell hτ z).mp hz
      exact ⟨b.1.le,b.2.le⟩
    · exact (isClosed_le continuous_const cont_q).inter (isClosed_le cont_q continuous_const)
  refine ⟨image ▸ conn.image F cf, fun z hz => inside (by linarith [(closedBounds hz).2,hτ.1]),?_⟩
  intro z hz
  apply regular
  rintro rfl
  have b := (closedBounds (frontier_subset_closure hz)).1
  norm_num [q] at b
  linarith

private theorem rect_compact (a b c d : ℝ) : IsCompact (rect a b c d) := isCompact_Icc

private theorem energy_coord (z : V) : energy coord z = 1 := by
  have h := (hasFDerivAt_apply (𝕜:=ℝ) 1 z).fderiv
  change fderiv ℝ coord z = _ at h
  simp [energy,h,Pi.single_apply]

private theorem total_area {a : ℝ} (ha : 0<a) (hs : a ≤ 1/4) :
    volume.real (shell ψ (1-a^4)) ≤ 4*a^3 := by
  have h := measureReal_mono (μ:=volume) (shell_outer ha hs)
    (rect_compact _ _ _ _).measure_lt_top.ne
  rw [show volume.real (outer a) = 4*a^3 by
    rw [outer,area_rect (by nlinarith [sq_nonneg a]) (by linarith)]; ring] at h
  exact h

private theorem box_variance {a m : ℝ} (ha : 0<a) (hs : a ≤ 1/4) :
    a^5/128 ≤ ∫ z in shell ψ (1-a^4), (coord z - m)^2 := by
  let A := shell ψ (1-a^4)
  let f (z : V) := (coord z-m)^2
  have fc : Continuous f := by unfold f coord; fun_prop
  have fi : IntegrableOn f A :=
    (fc.continuousOn.integrableOn_compact (μ:=volume) (rect_compact _ _ _ _)).mono_set (shell_outer ha hs)
  have lower (B : Set V) (meas : MeasurableSet B) (fin : volume B ≠ ⊤)
      (inc : B ⊆ A) (area : volume.real B = a^3/32)
      (away : ∀ z ∈ B, a^2/4 ≤ f z) :
      a^5/128 ≤ ∫ z in A, f z := by
    have g := setIntegral_ge_of_const_le meas fin away (fi.mono_set inc)
    rw [area,smul_eq_mul] at g
    have le := setIntegral_mono_set fi (ae_of_all _ (fun z => sq_nonneg (coord z-m))) (ae_of_all _ inc)
    calc
      a^5/128 = a^3/32*(a^2/4) := by ring
      _ ≤ _ := g.trans le
  by_cases h : m ≤ 0
  · refine lower (upperBox a) measurableSet_Icc (rect_compact _ _ _ _).measure_lt_top.ne (upper_in ha hs) ?_ ?_
    · rw [upperBox,area_rect (by nlinarith [sq_nonneg a]) (by linarith)]; ring
    · intro z hz
      have bound := ((rect_mem z).mp hz).2.1
      have v : a/2 ≤ coord z-m := by dsimp [coord]; linarith
      have b := pow_le_pow_left₀ (by positivity : 0 ≤ a/2) v 2
      dsimp [f]; nlinarith
  · refine lower (lowerBox a) measurableSet_Icc (rect_compact _ _ _ _).measure_lt_top.ne (lower_in ha hs) ?_ ?_
    · rw [lowerBox,area_rect (by nlinarith [sq_nonneg a]) (by linarith)]; ring
    · intro z hz
      have bound := ((rect_mem z).mp hz).2.2
      have v : a/2 ≤ m-coord z := by dsimp [coord]; linarith
      have b := pow_le_pow_left₀ (by positivity : 0 ≤ a/2) v 2
      dsimp [f]; nlinarith

end OMA.ShellExample


open OMA.S_mo_497372 OMA.ShellExample Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497372.main) := by
  intro universal
  obtain ⟨C,hC,est⟩ := universal 2 (by decide) ψ (by norm_num [ψ,q])
    smooth_ψ.continuous.continuousOn smooth_ψ.contDiffOn ψ_values (fun _ ht => geometry ht)
  let a := min (1/4 : ℝ) (1/(4096*C))
  have ha : 0<a := lt_min (by norm_num) (by positivity)
  have hs : a ≤ 1/4 := min_le_left _ _
  have small : a*(4096*C) ≤ 1 := (le_div_iff₀ (by positivity : 0<4096*C)).mp (min_le_right _ _)
  let A := shell ψ (1-a^4)
  have integ {f : V → ℝ} (h : Continuous f) : IntegrableOn f A :=
    (h.continuousOn.integrableOn_compact (μ:=volume) (rect_compact _ _ _ _)).mono_set (shell_outer ha hs)
  have cc : ContDiff ℝ 1 coord := by unfold coord; fun_prop
  have en : energy coord = fun _ : V => 1 := funext energy_coord
  have predicted := est _ (tau_mem ha hs) coord cc.contDiffOn (integ cc.continuous)
    (integ (cc.continuous.pow 2)) (by rw [en]; exact integ continuous_const)
  change (∫ z in A, (coord z - mean A coord)^2) ≤
    C * (volume.real A)^(2/((2:ℕ):ℝ)) * ∫ z in A, energy coord z at predicted
  rw [en,setIntegral_const,smul_eq_mul,mul_one] at predicted
  norm_num at predicted
  have actual := box_variance (m:=mean A coord) ha hs
  have ar : volume.real A ≤ 4*a^3 := total_area ha hs
  have sq := mul_self_le_mul_self (measureReal_nonneg (μ:=volume) (s:=A)) ar
  have bound : a^5/128 ≤ C*(4*a^3)*(4*a^3) :=
    (actual.trans predicted).trans (by linarith [mul_le_mul_of_nonneg_left sq hC.le])
  have big : a^5 ≤ a^5 * (2048*(a*C)) := by nlinarith only [bound]
  have needed := (le_mul_iff_one_le_right (pow_pos ha 5)).mp big
  linarith

