/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), PR #226641 (statement commit 98713eacb198bdb8deee6511d9066c3d97c22325), based on the MathOverflow question by asv (https://mathoverflow.net/questions/263086).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #227792.
Source: https://github.com/evnsnclr/open-math-agents/blob/7c5057937818a97c76e6c4f74177d11dd258a062/proofs/mo-263086.lean
Source commit: 7c5057937818a97c76e6c4f74177d11dd258a062
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
This revision removes unused base-universe theorems superseded by the lifted construction.
-/

import OMAStatements.S_mo_263086

/-
The crux is the following Fourier counterexample. For every smooth complex
function f on ℝ/ℤ, put Af = f/4 + f'/(2πi). For each integer n the eigenvalue
of A on the nth Fourier mode is n + 1/4. For every real r the smooth
r-eigenspace has dimension one when r is one of these eigenvalues and
dimension zero otherwise. For A² the same assertion holds with (n + 1/4)².
For every complex s with Re(s) > 1, the two zeta sums equal respectively
ζ_H(1/4,s) + exp(-πis) ζ_H(3/4,s) and ζ_H(1/4,2s) + ζ_H(3/4,2s),
where ζ_H is the Hurwitz zeta function. Both continuations are analytic
at zero, and -1 < Re(ζ_H(3/4,0)) < 0, so their exponential derivatives
violate multiplicativity for the pair (A,A).
-/

noncomputable section

namespace OMA.ZetaContinuation
open Complex HurwitzZeta Set Filter
open scoped Topology

def shift (n : ℤ) : ℝ := n + 1 / 4

theorem shift_inj : Function.Injective shift := by
  intro n m h
  apply Int.cast_injective (α := ℝ)
  unfold shift at h
  linarith

theorem shift_nonzero (n : ℤ) : shift n ≠ 0 := by
  intro h
  have he : (4 * (n : ℝ)) = -1 := by unfold shift at h; linarith
  have hi : 4 * n = -1 := by exact_mod_cast he
  omega

theorem square_inj : Function.Injective (fun n ↦ shift n ^ 2) := by
  intro n m h
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h) with he | he
  · exact shift_inj he
  · have hh : (2 * ((n : ℝ) + (m : ℝ))) = -1 := by unfold shift at he; linarith
    have hi : 2 * (n + m) = -1 := by exact_mod_cast hh
    omega

private def z (q : ℝ) (s : ℂ) : ℂ := hurwitzZeta (q : UnitAddCircle) s
private def twisting (s : ℂ) : ℂ := exp ((-(Real.pi : ℂ) * I) * s)

def ζ (s : ℂ) : ℂ := z (1 / 4) s + twisting s * z (3 / 4) s

def ζ₂ (s : ℂ) : ℂ := z (1 / 4) (2 * s) + z (3 / 4) (2 * s)

private theorem z_analytic {q : ℝ} {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (z q) s := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  exact (eventually_ne_nhds hs).mono fun _ hx ↦ differentiableAt_hurwitzZeta _ hx

private theorem z_meromorphic (q : ℝ) (s : ℂ) : MeromorphicAt (z q) s := by
  by_cases hs : s = 1
  · subst s
    let pole (w : ℂ) := 1 / (w - 1) / Gammaℝ w
    have hp : Meromorphic pole := by
      intro w
      change MeromorphicAt (fun t ↦ (1 / (t - 1)) * (Gammaℝ t)⁻¹) w
      apply MeromorphicAt.mul
      · fun_prop
      · exact (differentiable_Gammaℝ_inv.analyticAt w).meromorphicAt
    have hd : Differentiable ℂ (fun w : ℂ ↦ z q w - pole w) := by
      intro w
      by_cases hw : w = 1
      · subst w
        exact differentiableAt_hurwitzZeta_sub_one_div _
      · apply (differentiableAt_hurwitzZeta _ hw).sub
        change DifferentiableAt ℂ (fun t ↦ (1 / (t - 1)) * (Gammaℝ t)⁻¹) w
        have hsub : DifferentiableAt ℂ (fun t : ℂ ↦ t - 1) w :=
          differentiableAt_id.sub_const 1
        exact ((differentiableAt_const (c := (1 : ℂ))).div hsub
          (sub_ne_zero.mpr hw)).mul differentiable_Gammaℝ_inv.differentiableAt
    simpa only [Pi.add_apply, sub_add_cancel, show (fun w ↦ z q w - pole w) + pole = z q by funext w; exact sub_add_cancel _ _] using (hd.analyticAt 1).meromorphicAt.add (hp 1)
  · exact (z_analytic hs).meromorphicAt

theorem ζ_meromorphic (s : ℂ) : MeromorphicAt ζ s :=
  (z_meromorphic _ _).add ((by unfold twisting; fun_prop : AnalyticAt ℂ twisting s).meromorphicAt.mul
    (z_meromorphic _ _))

theorem ζ_analytic : AnalyticAt ℂ ζ 0 :=
  (z_analytic zero_ne_one).add ((by unfold twisting; fun_prop : AnalyticAt ℂ twisting 0).mul
    (z_analytic zero_ne_one))

theorem ζ₂_meromorphic (s : ℂ) : MeromorphicAt ζ₂ s := by
  exact ((z_meromorphic (1 / 4) (2 * s)).comp_analyticAt (g := fun w : ℂ ↦ 2 * w)
    (by fun_prop)).add ((z_meromorphic (3 / 4) (2 * s)).comp_analyticAt
      (g := fun w : ℂ ↦ 2 * w) (by fun_prop))

theorem ζ₂_analytic : AnalyticAt ℂ ζ₂ 0 := by
  have h : (2 : ℂ) * 0 ≠ 1 := by simp
  have hd : AnalyticAt ℂ (fun w : ℂ ↦ 2 * w) 0 := by fun_prop
  exact ((z_analytic (q := 1 / 4) h).comp hd).add ((z_analytic (q := 3 / 4) h).comp hd)

private theorem z_hasSum {q : ℝ} (hq : q ∈ Icc 0 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + q) ^ (-s)) (z q s) := by
  simpa only [z, cpow_neg, one_div] using hasSum_hurwitzZeta_of_one_lt_re hq hs

private theorem shift_neg_nat (n : ℕ) :
    shift (-(n + 1 : ℤ)) = -((n : ℝ) + 3 / 4) := by
  unfold shift
  push_cast
  ring

private theorem shift_nat (n : ℕ) : shift n = (n : ℝ) + 1 / 4 := by simp [shift]

theorem ζ_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n ↦ (shift n : ℂ) ^ (-s)) (ζ s) := by
  have h₁ := z_hasSum (q := 1 / 4) (by norm_num) hs
  have h₂ := (z_hasSum (q := 3 / 4) (by norm_num) hs).mul_left (twisting s)
  apply HasSum.of_nat_of_neg_add_one
  · simpa only [shift_nat, ofReal_add, ofReal_natCast] using h₁
  · refine h₂.congr_fun fun n ↦ ?_
    rw [shift_neg_nat, ofReal_cpow_of_nonpos (neg_nonpos.mpr (by positivity))]
    push_cast
    rw [neg_neg]
    unfold twisting
    rw [mul_comm]
    congr 2
    ring

private theorem square_cpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ((x ^ 2 : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-(2 * s)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero _ hx.ne')),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log (sq_nonneg x),
    ← ofReal_log hx.le, Real.log_pow, ofReal_mul, ofReal_natCast]
  congr 1
  ring

theorem ζ₂_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n ↦ ((shift n ^ 2 : ℝ) : ℂ) ^ (-s)) (ζ₂ s) := by
  have hh : 1 < (2 * s).re := by simp [mul_re]; linarith
  have h₁ := z_hasSum (q := 1 / 4) (by norm_num) hh
  have h₂ := z_hasSum (q := 3 / 4) (by norm_num) hh
  apply HasSum.of_nat_of_neg_add_one
  · refine h₁.congr_fun fun n ↦ ?_
    rw [shift_nat, square_cpow _ (by positivity)]
    norm_cast
  · refine h₂.congr_fun fun n ↦ ?_
    rw [shift_neg_nat, neg_sq, square_cpow _ (by positivity)]
    norm_cast

private theorem deriv_relation :
    2 * deriv ζ 0 = deriv ζ₂ 0 - (2 * Real.pi * I) * z (3 / 4) 0 := by
  have h₁ := (z_analytic (q := 1 / 4) zero_ne_one).differentiableAt.hasDerivAt
  have h₂ := (z_analytic (q := 3 / 4) zero_ne_one).differentiableAt.hasDerivAt
  have ht : HasDerivAt twisting (-(Real.pi : ℂ) * I) 0 := by
    unfold twisting
    have hh : HasDerivAt (fun w : ℂ ↦ (-(Real.pi : ℂ) * I) * w)
        (-(Real.pi : ℂ) * I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(Real.pi : ℂ) * I)
    simpa only [mul_zero, exp_zero, one_mul] using hh.cexp
  have hd : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have hh₁ : HasDerivAt (fun w : ℂ ↦ z (1 / 4) (2 * w)) (deriv (z (1 / 4)) 0 * 2) 0 := by
    exact h₁.comp_of_eq 0 hd (by simp)
  have hh₂ : HasDerivAt (fun w : ℂ ↦ z (3 / 4) (2 * w)) (deriv (z (3 / 4)) 0 * 2) 0 := by
    exact h₂.comp_of_eq 0 hd (by simp)
  change 2 * deriv (z (1 / 4) + twisting * z (3 / 4)) 0 =
    deriv ((fun w : ℂ ↦ z (1 / 4) (2 * w)) + (fun w : ℂ ↦ z (3 / 4) (2 * w))) 0 - _
  rw [(h₁.add (ht.mul h₂)).deriv, (hh₁.add hh₂).deriv]
  simp [twisting]
  ring

private theorem sine_coeff (k : ℕ) (r : ℝ) :
    Real.sin (2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + r)) =
      Real.sin (Real.pi / 2 * r) := by
  rw [show 2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + r) =
    Real.pi / 2 * r + (k : ℤ) * (2 * Real.pi) by push_cast; ring]
  exact Real.sin_add_int_mul_two_pi _ _

private theorem sinZeta_bounds_at {r : ℝ} (hr : 1 < r) :
    1 - (3 : ℝ) ^ (-r) ≤ (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) (r : ℂ)).re ∧
      (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) (r : ℂ)).re ≤ 1 := by
  let a (n : ℕ) := (n : ℝ) ^ (-r)
  let f (n : ℕ) := Real.sin (2 * Real.pi * (1 / 4) * n) * a n
  have hs := hasSum_nat_sinZeta (1 / 4) (s := (r : ℂ)) (by simpa using hr)
  have hsum : HasSum f (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) (r : ℂ)).re := by
    refine (Complex.reCLM.hasSum hs).congr_fun fun n ↦ ?_
    rw [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity),
      ← Complex.ofReal_div, Complex.ofReal_re]
    dsimp [f, a]
    rw [Real.rpow_neg (by positivity)]
    simp only [div_eq_mul_inv]
  have hsin3 : Real.sin (Real.pi / 2 * 3) = -1 := by
    rw [show Real.pi / 2 * 3 = -(Real.pi / 2) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_neg, Real.sin_pi_div_two]
  have hblock (k : ℕ) :
      (∑ n ∈ Finset.range (4 * (k + 1)), f n) =
        (∑ n ∈ Finset.range (4 * k), f n) + (a (4 * k + 1) - a (4 * k + 3)) := by
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, Finset.sum_range_add]
    congr 1
    norm_num [Finset.sum_range_succ, f, sine_coeff, Real.sin_pi_div_two, hsin3,
      show Real.pi / 2 * 2 = Real.pi by ring]
    ring
  have hanti {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : a n ≤ a m :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmn) (by linarith)
  have hbound (k : ℕ) :
      1 - a 3 ≤ (∑ n ∈ Finset.range (4 * (k + 1)), f n) ∧
        (∑ n ∈ Finset.range (4 * (k + 1)), f n) ≤ 1 - a (4 * k + 3) := by
    induction k with
    | zero =>
      rw [hblock 0]
      simp [a]
    | succ k ih =>
      rw [hblock (k + 1)]
      have h₁ : a (4 * (k + 1) + 3) ≤ a (4 * (k + 1) + 1) := hanti (by omega) (by omega)
      have h₂ : a (4 * (k + 1) + 1) ≤ a (4 * k + 3) := hanti (by omega) (by omega)
      constructor <;> linarith [ih.1, ih.2]
  have hn : Tendsto (fun k : ℕ ↦ 4 * (k + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact eventually_atTop.2 ⟨n, fun k hk ↦ by omega⟩
  have hlim := hsum.tendsto_sum_nat.comp hn
  exact ⟨ge_of_tendsto' hlim fun k ↦ (hbound k).1,
    le_of_tendsto' hlim fun k ↦ (hbound k).2.trans (sub_le_self _ (by positivity))⟩

private theorem sinZeta_bounds :
    (2 / 3 : ℝ) ≤ (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) 1).re ∧
      (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) 1).re ≤ 1 := by
  let f (r : ℝ) := (sinZeta ((1 / 4 : ℝ) : UnitAddCircle) (r : ℂ)).re
  let g (r : ℝ) := 1 - (3 : ℝ) ^ (-r)
  have hf : Continuous f :=
    Complex.continuous_re.comp ((differentiableAt_sinZeta _).continuous.comp Complex.continuous_ofReal)
  have hg : Continuous g :=
    continuous_const.sub (continuous_const.rpow continuous_id.neg fun _ ↦ Or.inl (by norm_num))
  have hf' := (hf.continuousAt (x := 1)).continuousWithinAt (s := Ioi 1)
  have hg' := (hg.continuousAt (x := 1)).continuousWithinAt (s := Ioi 1)
  have he := eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)
  have hl := le_of_tendsto_of_tendsto hg' hf' (he.mono fun r hr ↦ (sinZeta_bounds_at hr).1)
  have hu := le_of_tendsto hf' (he.mono fun r hr ↦ (sinZeta_bounds_at hr).2)
  have hval : g 1 = (2 / 3 : ℝ) := by norm_num [g, Real.rpow_neg_one]
  rw [hval] at hl
  simpa [f] using And.intro hl hu

private theorem negative_sector_bounds : -(1 : ℝ) < (z (3 / 4) 0).re ∧
    (z (3 / 4) 0).re < 0 := by
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hq : ((3 / 4 : ℝ) : UnitAddCircle) = -q := by
    rw [show (3 / 4 : ℝ) = -(1 / 4) + 1 by norm_num, AddCircle.coe_add_period, AddCircle.coe_neg]
  have hne : ((3 / 4 : ℝ) : UnitAddCircle) ≠ 0 := fun h ↦
    (by norm_num : (3 / 4 : ℝ) ≠ 0)
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (by norm_num)).mp h)
  have hns (n : ℕ) : (1 : ℂ) ≠ -(n : ℂ) := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := hurwitzZetaOdd_one_sub q hns
  rw [sub_self, mul_one, cpow_neg_one, Complex.Gamma_one, mul_one, Complex.sin_pi_div_two, mul_one] at h
  unfold z hurwitzZeta
  rw [hurwitzZetaEven_apply_zero, if_neg hne, zero_add, hq, hurwitzZetaOdd_neg, h]
  have hscale : (2 : ℂ) * (2 * (Real.pi : ℂ))⁻¹ = ((Real.pi⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  simp only [hscale, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  obtain ⟨hl, hu⟩ := sinZeta_bounds
  have hp : 0 < Real.pi := Real.pi_pos
  have hp' : 1 < Real.pi := by linarith [Real.pi_gt_three]
  change -(1 : ℝ) < -(Real.pi⁻¹ * (sinZeta q 1).re) ∧
    -(Real.pi⁻¹ * (sinZeta q 1).re) < 0
  constructor
  · have hb : Real.pi⁻¹ * (sinZeta q 1).re < 1 := by
      rw [← div_eq_inv_mul]
      exact (div_lt_one hp).2 (lt_of_le_of_lt hu hp')
    linarith
  · have hb : 0 < Real.pi⁻¹ * (sinZeta q 1).re :=
      mul_pos (inv_pos.mpr hp) (lt_of_lt_of_le (by norm_num) hl)
    linarith

theorem determinants_ne :
    exp (-deriv ζ₂ 0) ≠ exp (-deriv ζ 0) * exp (-deriv ζ 0) := by
  intro h
  rw [← exp_add, exp_eq_exp_iff_exp_sub_eq_one] at h
  have hd : -deriv ζ₂ 0 - (-deriv ζ 0 + -deriv ζ 0) =
      -(z (3 / 4) 0) * (2 * Real.pi * I) := by
    linear_combination deriv_relation
  rw [hd, exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hc : (2 * Real.pi * I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have he := mul_right_cancel₀ hc hn
  have hreal : -(z (3 / 4) 0).re = (n : ℝ) := by simpa using congrArg re he
  have ⟨hlo, hhi⟩ := negative_sector_bounds
  have h₀ : 0 < (n : ℝ) := by linarith
  have h₁ : (n : ℝ) < 1 := by linarith
  have hn₀ : 0 < n := by exact_mod_cast h₀
  have hn₁ : n < 1 := by exact_mod_cast h₁
  omega

end OMA.ZetaContinuation

namespace OMA.ZetaDiagonal
open OMA.S_mo_263086 Set Filter
open scoped InnerProductSpace Topology

variable {S : Type*} [AddCommGroup S] [Module ℂ S]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*}
variable (D : Module.End ℂ S) (j : S →ₗ[ℂ] H) (b : HilbertBasis ι ℂ H)
variable (v : ι → S) (ev : ι → ℝ)

theorem repr_eq
    (hv : ∀ n, j (v n) = b n)
    (hD : ∀ n, D (v n) = (ev n : ℂ) • v n)
    (h : ∀ f : S, ⟪j (D f), u⟫_ℂ = ⟪j f, w⟫_ℂ) (n : ι) :
    b.repr w n = (ev n : ℂ) * b.repr u n := by
  have he := h (v n)
  rw [hD, map_smul, hv, inner_smul_left] at he
  simpa only [b.repr_apply_apply, Complex.conj_ofReal] using he.symm

theorem graph_closure
    (hv : ∀ n, j (v n) = b n)
    (hD : ∀ n, D (v n) = (ev n : ℂ) • v n)
    (hs : ∀ f g : S, ⟪j (D f), j g⟫_ℂ = ⟪j f, j (D g)⟫_ℂ)
    (u w : H) :
    (u, w) ∈ closure (range (fun f : S ↦ (j f, j (D f)))) ↔
      ∀ f : S, ⟪j (D f), u⟫_ℂ = ⟪j f, w⟫_ℂ := by
  constructor
  · intro h f
    have hc : IsClosed {z : H × H | ⟪j (D f), z.1⟫_ℂ = ⟪j f, z.2⟫_ℂ} :=
      isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
    exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact hs f g) hc h
  · intro h
    have hsum := (b.hasSum_repr u).prodMk (b.hasSum_repr w)
    apply mem_closure_of_tendsto hsum
    apply Eventually.of_forall
    intro s
    refine ⟨∑ n ∈ s, b.repr u n • v n, ?_⟩
    apply Prod.ext
    · simp only [map_sum, map_smul, hv, Prod.fst_sum]
    · simp only [map_sum, map_smul, hv, hD, smul_smul, Prod.snd_sum,
        repr_eq D j b v ev hv hD h, mul_comm (b.repr u _)]

theorem eigenspace_single
    (hv : ∀ n, j (v n) = b n) (hj : Function.Injective j)
    (hD : ∀ n, D (v n) = (ev n : ℂ) • v n)
    (hs : ∀ f n, b.repr (j (D f)) n = (ev n : ℂ) * b.repr (j f) n)
    (hevinj : Function.Injective ev) (k : ι) :
    D.eigenspace (ev k : ℂ) = ℂ ∙ v k := by
  classical
  apply le_antisymm
  · intro f hf
    have hzero (n : ι) (hn : n ≠ k) : b.repr (j f) n = 0 := by
      have he := hs f n
      rw [Module.End.mem_eigenspace_iff.mp hf, map_smul, map_smul] at he
      have hc : (ev k : ℂ) ≠ ev n := fun e ↦ hn ((hevinj (Complex.ofReal_injective e)).symm)
      change (ev k : ℂ) * b.repr (j f) n = (ev n : ℂ) * b.repr (j f) n at he
      by_contra hne
      exact hc (mul_right_cancel₀ hne he)
    have hsum := hasSum_single (f := fun n ↦ b.repr (j f) n • b n) k (fun n hn ↦ by rw [hzero n hn, zero_smul])
    have he := (b.hasSum_repr (j f)).unique hsum
    apply Submodule.mem_span_singleton.mpr
    refine ⟨b.repr (j f) k, hj ?_⟩
    rw [map_smul, hv]
    exact he.symm
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr (hD k))

theorem eigenspace_bot
    (hj : Function.Injective j)
    (hs : ∀ f n, b.repr (j (D f)) n = (ev n : ℂ) * b.repr (j f) n)
    (r : ℝ) (hr : r ∉ range ev) :
    D.eigenspace (r : ℂ) = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hz (n : ι) : b.repr (j f) n = 0 := by
    have he := hs f n
    rw [Module.End.mem_eigenspace_iff.mp hf, map_smul, map_smul] at he
    have hc : (r : ℂ) ≠ ev n := fun e ↦ hr ⟨n, (Complex.ofReal_injective e).symm⟩
    change (r : ℂ) * b.repr (j f) n = (ev n : ℂ) * b.repr (j f) n at he
    by_contra hne
    exact hc (mul_right_cancel₀ hne he)
  suffices f = 0 by subst f; exact Submodule.zero_mem _
  apply hj
  apply b.repr.injective
  ext n
  simpa using hz n

theorem spectral_sum
    (hv : ∀ n, j (v n) = b n) (hj : Function.Injective j)
    (hD : ∀ n, D (v n) = (ev n : ℂ) • v n)
    (hs : ∀ f n, b.repr (j (D f)) n = (ev n : ℂ) * b.repr (j f) n)
    (hevinj : Function.Injective ev) (hnz : ∀ n, ev n ≠ 0) (φ : ℝ → ℂ) :
    (∀ r : ℝ, FiniteDimensional ℂ (D.eigenspace (r : ℂ))) ∧
      ∀ z : ℂ, HasSum (fun n ↦ φ (ev n)) z →
        HasSum (fun r : {r : ℝ // r ≠ 0} ↦
          (Module.finrank ℂ (D.eigenspace (r.val : ℂ)) : ℂ) * φ r.val) z := by
  classical
  have hsingle := eigenspace_single D j b v ev hv hj hD hs hevinj
  have hbot := eigenspace_bot D j b ev hj hs
  have hnonzero (n : ι) : v n ≠ 0 := by
    intro h
    exact b.orthonormal.ne_zero n (by rw [← hv, h, map_zero])
  constructor
  · intro r
    by_cases hr : r ∈ range ev
    · obtain ⟨n, rfl⟩ := hr
      rw [hsingle n]
      infer_instance
    · rw [hbot r hr]
      infer_instance
  · intro z hz
    let inc (n : ι) : {r : ℝ // r ≠ 0} := ⟨ev n, hnz n⟩
    have hi : Function.Injective inc := fun _ _ h ↦ hevinj (congrArg Subtype.val h)
    apply (hi.hasSum_iff ?_).mp
    · exact hz.congr_fun (fun n ↦ by
        change (Module.finrank ℂ (D.eigenspace (ev n : ℂ)) : ℂ) * φ (ev n) = φ (ev n)
        rw [hsingle n, finrank_span_singleton (hnonzero n), Nat.cast_one, one_mul])
    · intro r hr
      have hno : r.val ∉ range ev := fun ⟨n, hn⟩ ↦ hr ⟨n, Subtype.ext hn⟩
      rw [hbot r.val hno, finrank_bot, Nat.cast_zero, zero_mul]

end OMA.ZetaDiagonal

namespace OMA.ZetaCircle
open OMA.S_mo_263086 Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff InnerProductSpace Topology

private abbrev C := UnitAddCircle
private abbrev E := Coordinates 1

private def coord : ℝ ≃L[ℝ] E :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm

private def repr (x : C) : ℝ := AddCircle.equivIco 1 0 x

private theorem coe_repr (x : C) : (repr x : C) = x :=
  AddCircle.coe_equivIco

private def chart (a : ℝ) : OpenPartialHomeomorph C E :=
  (AddCircle.openPartialHomeomorphCoe 1 a).symm.transHomeomorph coord.toHomeomorph

private theorem chart_source (a : ℝ) : (chart a).source = {(a : C)}ᶜ := rfl

private theorem chart_target (a : ℝ) :
    (chart a).target = coord.symm ⁻¹' Ioo a (a + 1) := by
  rfl

private theorem chart_symm (a : ℝ) (y : E) :
    (chart a).symm y = (coord.symm y : C) := rfl

private instance : ChartedSpace E C where
  atlas := range chart
  chartAt x := chart (repr x - 1 / 2)
  mem_chart_source x := by
    let a := repr x - 1 / 2
    have h : coord (repr x) ∈ (chart a).symm.source := by
      rw [OpenPartialHomeomorph.symm_source, chart_target]
      change coord.symm (coord (repr x)) ∈ Ioo a (a + 1)
      rw [coord.symm_apply_apply]
      constructor <;> dsimp [a] <;> linarith
    have hm := (chart a).symm.map_source h
    change (chart a).symm (coord (repr x)) ∈ (chart a).source at hm
    rwa [chart_symm, coord.symm_apply_apply, coe_repr] at hm
  chart_mem_atlas x := mem_range_self _

private theorem chartAt_symm (x : C) (y : E) :
    (chartAt E x).symm y = (coord.symm y : C) := rfl

private theorem transition (a b : ℝ) (y : E)
    (hy : y ∈ ((chart a).symm.trans (chart b)).source) :
    ∃ c : ℝ, (fun z : E ↦ z + coord c) =ᶠ[𝓝 y]
      ((chart a).symm.trans (chart b)) := by
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff] at hy
  let w := chart b ((chart a).symm y)
  let c := coord.symm w - coord.symm y
  have hw : w ∈ (chart b).target := (chart b).map_source hy.2
  have hc : (c : C) = 0 := by
    change ((coord.symm w - coord.symm y : ℝ) : C) = 0
    rw [AddCircle.coe_sub, ← chart_symm b, (chart b).left_inv hy.2, chart_symm]
    exact sub_self _
  have hy' : y + coord c = w := by
    apply coord.symm.injective
    simp [c]
  have hm : ∀ᶠ z : E in 𝓝 y, z + coord c ∈ (chart b).target :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by
        apply (chart b).open_target.mem_nhds
        change y + coord c ∈ (chart b).target
        rwa [hy'])
  refine ⟨c, hm.mono fun z hz ↦ ?_⟩
  have hp : (chart b).symm (z + coord c) = (chart a).symm z := by
    simp [chart_symm, hc]
  change z + coord c = chart b ((chart a).symm z)
  rw [← hp, (chart b).right_inv hz]

private instance : IsManifold (𝓘(ℝ, E)) ∞ C := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  intro y hy
  obtain ⟨c, hc⟩ := transition a b y hy
  exact (contDiff_id.add contDiff_const).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (hc.filter_mono nhdsWithin_le_nhds).symm hc.symm.eq_of_nhds

private abbrev V := Bundle.Trivial C ℂ
private abbrev S := SmoothSections 1 ℂ V

private theorem smooth_iff (f : C → ℂ) :
    f ∈ S ↔ ContDiff ℝ ∞ (fun t : ℝ ↦ f (t : C)) := by
  constructor
  · intro hf
    rw [contDiff_iff_contDiffAt]
    intro t
    let x : C := t
    let e := chartAt E x
    have hmem : e x ∈ e.target := e.map_source (mem_chart_source E x)
    have hloc : ContDiffOn ℝ ∞ (fun y : E ↦ f (coord.symm y : C)) e.target := by
      simpa [SmoothSections, chartAt_symm] using hf x
    have hloc' := hloc.contDiffAt (e.open_target.mem_nhds hmem)
    let c := coord.symm (e x) - t
    have hc : (c : C) = 0 := by
      rw [show c = coord.symm (e x) - t by rfl, AddCircle.coe_sub, ← chartAt_symm x,
        e.left_inv (mem_chart_source E x)]
      exact sub_self x
    have hm : coord (t + c) = e x := by
      simp [c, e]
    have hmap : ContDiffAt ℝ ∞ (fun s : ℝ ↦ coord (s + c)) t :=
      coord.contDiff.contDiffAt.comp t (contDiff_id.add contDiff_const).contDiffAt
    have h := (hm ▸ hloc').comp t hmap
    simpa [Function.comp_def, AddCircle.coe_add, hc] using h
  · intro hf x
    have hc : ContDiff ℝ ∞ (fun y : E ↦ f (coord.symm y : C)) :=
      hf.comp coord.symm.contDiff
    simpa [chartAt_symm] using hc.contDiffOn (s := (chartAt E x).target)

private def lift (f : C → ℂ) (t : ℝ) : ℂ := f (t : C)

private theorem lift_smooth (u : S) : ContDiff ℝ ∞ (lift u.val) :=
  (smooth_iff _).mp u.property

private theorem lift_periodic (f : C → ℂ) : Function.Periodic (lift f) 1 := by
  intro t
  simp [lift]

private theorem deriv_periodic {f : ℝ → ℂ} (hf : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrFun (congrArg deriv (funext hf)) t

private def omega : ℂ := 2 * Real.pi * Complex.I

private theorem omega_ne : omega ≠ 0 := by
  unfold omega
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private def diff (u : S) : S :=
  ⟨(deriv_periodic (lift_periodic u.val)).lift, by
    apply (smooth_iff _).mpr
    simp only [Function.Periodic.lift_coe]
    exact (contDiff_infty_iff_deriv.mp (lift_smooth u)).2⟩

private theorem diff_coe (u : S) (t : ℝ) :
    (diff u).val (t : C) = deriv (lift u.val) t :=
  Function.Periodic.lift_coe (deriv_periodic (lift_periodic u.val)) t

private theorem section_coe_ext {u v : S} (h : ∀ t : ℝ, u.val (t : C) = v.val (t : C)) :
    u = v := by
  apply Subtype.ext
  funext x
  exact (congrArg (fun y : C ↦ (u.val y : ℂ)) (coe_repr x).symm).trans
    ((h (repr x)).trans (congrArg (fun y : C ↦ (v.val y : ℂ)) (coe_repr x)))

private def D : Module.End ℂ S where
  toFun := diff
  map_add' u v := by
    apply section_coe_ext
    intro t
    simp only [diff_coe]
    exact deriv_add ((lift_smooth u).differentiable (by simp) t)
      ((lift_smooth v).differentiable (by simp) t)
  map_smul' z u := by
    apply section_coe_ext
    intro t
    simp only [diff_coe, RingHom.id_apply]
    exact deriv_const_smul z ((lift_smooth u).differentiable (by simp) t)

private def A : Module.End ℂ S := omega⁻¹ • D + (1 / 4 : ℂ) • LinearMap.id

private theorem A_coe (u : S) (t : ℝ) :
    (A u).val (t : C) = omega⁻¹ * deriv (lift u.val) t + (1 / 4 : ℂ) * lift u.val t := by
  change omega⁻¹ * (diff u).val (t : C) + (1 / 4 : ℂ) * lift u.val t = _
  rw [diff_coe]

private def mode (n : ℤ) : S := ⟨fourier n, by
  apply (smooth_iff _).mpr
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  ⟩

private theorem mode_lift (n : ℤ) (t : ℝ) :
    lift (mode n).val t = Complex.exp (omega * n * t) := by
  simp [lift, mode, omega]

private abbrev eig := ZetaContinuation.shift

private theorem mode_eigen (n : ℤ) : A (mode n) = (eig n : ℂ) • mode n := by
  apply section_coe_ext
  intro t
  rw [A_coe]
  simp only [show lift (mode n).val = fun v : ℝ ↦ Complex.exp (omega * n * v)
    from funext (mode_lift n)]
  have h := ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul
    (omega * (n : ℂ))).cexp (x := t)
  simp only [Complex.ofRealCLM_apply] at h
  rw [h.deriv]
  change omega⁻¹ * (Complex.exp _ * (omega * (n : ℂ) * (↑(1 : ℝ) : ℂ))) +
    (1 / 4 : ℂ) * Complex.exp _ = (eig n : ℂ) * lift (mode n).val t
  rw [mode_lift]
  simp only [Complex.ofReal_one, mul_one]
  push_cast [eig, ZetaContinuation.shift]
  field_simp [omega_ne]

private def toContinuous : S →ₗ[ℂ] C(C, ℂ) where
  toFun u := ⟨u.val, isQuotientMap_quotient_mk'.continuous_iff.mpr
    (lift_smooth u).continuous⟩
  map_add' u v := by ext x; rfl
  map_smul' z u := by ext x; rfl

private abbrev μ : Measure C := AddCircle.haarAddCircle
private abbrev Hil := Lp ℂ 2 μ

private def j : S →ₗ[ℂ] Hil :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp toContinuous

private theorem volume_eq : (volume : Measure C) = μ := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

private theorem j_injective : Function.Injective j := by
  have : μ.IsOpenPosMeasure := volume_eq ▸ inferInstanceAs (volume : Measure C).IsOpenPosMeasure
  intro u v h
  apply Subtype.ext
  exact congrArg (fun f : C(C, ℂ) ↦ (f : C → ℂ))
    (ContinuousMap.toLp_injective μ h)

private theorem j_mode (n : ℤ) : j (mode n) = fourierBasis n := by
  rw [coe_fourierBasis]
  rfl

private theorem j_dense : DenseRange j := by
  have h : Submodule.span ℂ (range (fourierBasis : ℤ → Hil)) ≤ LinearMap.range j := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨mode n, j_mode n⟩
  intro x
  have hx : x ∈ (Submodule.span ℂ (range (fourierBasis : ℤ → Hil))).topologicalClosure := by
    rw [HilbertBasis.dense_span]
    trivial
  exact closure_mono h hx

private theorem j_inner (u v : S) :
    ⟪j u, j v⟫_ℂ = ∫ x, ⟪u.val x, v.val x⟫_ℂ ∂μ := by
  simpa [j, toContinuous] using ContinuousMap.inner_toLp μ (toContinuous u) (toContinuous v)

private theorem omega_conj_inv : (starRingEnd ℂ) (omega⁻¹) = -omega⁻¹ := by
  simp [omega, map_inv₀, Complex.conj_ofNat]

private theorem A_sym (u v : S) : ⟪j (A u), j v⟫_ℂ = ⟪j u, j (A v)⟫_ℂ := by
  let f := lift u.val
  let g := lift v.val
  have hf := lift_smooth u
  have hg := lift_smooth v
  have hfd := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hgd := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t ↦ (starRingEnd ℂ) (f t)) (v := g) (u' := fun t ↦ (starRingEnd ℂ) (deriv f t))
    (v' := deriv g)
    (fun t _ ↦ by
      simpa [f, Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
        ((hf.differentiable (by simp) t).hasDerivAt))
    (fun t _ ↦ (hg.differentiable (by simp) t).hasDerivAt)
    ((Complex.continuous_conj.comp hfd).intervalIntegrable _ _) (hgd.intervalIntegrable _ _)
  have hf1 : f 1 = f 0 := by simpa [f] using lift_periodic u.val 0
  have hg1 : g 1 = g 0 := by simpa [g] using lift_periodic v.val 0
  rw [hf1, hg1, sub_self, zero_sub] at hp
  simp only [j_inner, ← volume_eq, ← UnitAddCircle.intervalIntegral_preimage (0 : ℝ),
    zero_add, RCLike.inner_apply, A_coe, map_add, map_mul, omega_conj_inv]
  have hr : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by simp [Complex.conj_ofNat]
  simp only [hr]
  have h₁ : Continuous (fun t ↦ -omega⁻¹ * ((starRingEnd ℂ) (deriv f t) * g t)) :=
    continuous_const.mul ((Complex.continuous_conj.comp hfd).mul hg.continuous)
  have h₂ : Continuous (fun t ↦ (1 / 4 : ℂ) * ((starRingEnd ℂ) (f t) * g t)) :=
    continuous_const.mul ((Complex.continuous_conj.comp hf.continuous).mul hg.continuous)
  have h₃ : Continuous (fun t ↦ omega⁻¹ * ((starRingEnd ℂ) (f t) * deriv g t)) :=
    continuous_const.mul ((Complex.continuous_conj.comp hf.continuous).mul hgd)
  change (∫ t in (0 : ℝ)..1, g t * (-omega⁻¹ * (starRingEnd ℂ) (deriv f t) +
      (1 / 4 : ℂ) * (starRingEnd ℂ) (f t))) =
    ∫ t in (0 : ℝ)..1, (omega⁻¹ * deriv g t + (1 / 4 : ℂ) * g t) * (starRingEnd ℂ) (f t)
  calc
    _ = ∫ t in (0 : ℝ)..1, -omega⁻¹ * ((starRingEnd ℂ) (deriv f t) * g t) +
        (1 / 4 : ℂ) * ((starRingEnd ℂ) (f t) * g t) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = ∫ t in (0 : ℝ)..1, omega⁻¹ * ((starRingEnd ℂ) (f t) * deriv g t) +
        (1 / 4 : ℂ) * ((starRingEnd ℂ) (f t) * g t) := by
      rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
        intervalIntegral.integral_add (h₃.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hp]
      ring
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      ring

private theorem A_surjective : Function.Surjective A := by
  intro u
  let k : ℂ := omega / 4
  let e (t : ℝ) := Complex.exp (k * t)
  let w (t : ℝ) := e t * (omega * lift u.val t)
  let P (t : ℝ) := ∫ x in (0 : ℝ)..t, w x
  have he : ContDiff ℝ ∞ e :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hw : ContDiff ℝ ∞ w := he.mul (contDiff_const.mul (lift_smooth u))
  have hP (t : ℝ) : HasDerivAt P (w t) t :=
    intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable _ _)
      hw.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuous.continuousAt
  have hPs : ContDiff ℝ ∞ P := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun t ↦ (hP t).differentiableAt, by simpa only [funext (fun t ↦ (hP t).deriv)] using hw⟩
  have he_add (t r : ℝ) : e (t + r) = e t * e r := by
    simp [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  have he1 : e 1 = Complex.I := by
    change Complex.exp (k * (↑(1 : ℝ) : ℂ)) = Complex.I
    rw [Complex.ofReal_one, mul_one, show k = (Real.pi : ℂ) / 2 * Complex.I by
      unfold k omega; ring, Complex.exp_pi_div_two_mul_I]
  have he_ne : e 1 - 1 ≠ 0 := by
    rw [he1]
    intro h
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simp at hh
  have hP_add (t : ℝ) : P (t + 1) = P 1 + e 1 * P t := by
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hw.continuous.intervalIntegrable 0 1) (hw.continuous.intervalIntegrable 1 (t + 1))
    unfold P
    rw [← hs, ← show (∫ x in (0 : ℝ)..t, w (x + 1)) = ∫ x in (1 : ℝ)..t + 1, w x by
      simp [intervalIntegral.integral_comp_add_right]]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [w, he_add]
    rw [show lift u.val (x + 1) = lift u.val x from lift_periodic u.val x]
    ring
  let c := P 1 / (e 1 - 1)
  have hc : P 1 = (e 1 - 1) * c := by
    unfold c
    field_simp
  let ei (t : ℝ) := Complex.exp (-k * t)
  have hei (t : ℝ) : ei t * e t = 1 := by
    rw [show ei t * e t = Complex.exp (-k * t) * Complex.exp (k * t) from rfl,
      ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  let f (t : ℝ) := ei t * (c + P t)
  have hper : Function.Periodic f 1 := by
    intro t
    apply mul_left_cancel₀ (a := e (t + 1)) (Complex.exp_ne_zero _)
    change e (t + 1) * (ei (t + 1) * (c + P (t + 1))) = e (t + 1) * (ei t * (c + P t))
    have hien (r : ℝ) : e r * ei r = 1 := (mul_comm _ _).trans (hei r)
    rw [← mul_assoc, hien, one_mul, hP_add, hc, he_add, mul_comm (e t) (e 1)]
    rw [mul_assoc, ← mul_assoc (e t), hien, one_mul]
    ring
  have hfe : ContDiff ℝ ∞ ei :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hfs : ContDiff ℝ ∞ f := hfe.mul (contDiff_const.add hPs)
  let v : S := ⟨hper.lift, (smooth_iff _).mpr (by simpa only [Function.Periodic.lift_coe] using hfs)⟩
  have hv : lift v.val = f := funext (Function.Periodic.lift_coe hper)
  refine ⟨v, section_coe_ext fun t ↦ ?_⟩
  have hdei : HasDerivAt ei (ei t * -k) t := by
    have h : HasDerivAt (fun z : ℂ ↦ Complex.exp (-k * z)) (ei t * -k) (t : ℂ) := by
      simpa [ei] using ((hasDerivAt_id (t : ℂ)).const_mul (-k)).cexp
    exact h.comp_ofReal
  have hd := (hdei.mul ((hP t).const_add c)).deriv
  rw [A_coe, hv]
  change omega⁻¹ * deriv (ei * (fun r ↦ c + P r)) t + (1 / 4 : ℂ) * f t = _
  rw [hd]
  change omega⁻¹ * (ei t * -k * (c + P t) + ei t * (e t * (omega * lift u.val t))) +
    (1 / 4 : ℂ) * (ei t * (c + P t)) = lift u.val t
  rw [← mul_assoc (ei t), hei, one_mul]
  unfold k
  field_simp [omega_ne]
  ring

private theorem chart_measure (a : ℝ) :
    Measure.map (chart a) (μ.restrict (chart a).source) = volume.restrict (chart a).target := by
  let e := chart a
  change Measure.map e (μ.restrict e.source) = volume.restrict e.target
  have hm : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hm hs, Measure.restrict_apply₀
    (hm.nullMeasurable hs), Measure.restrict_apply hs, ← volume_eq]
  have hm' : Measurable (fun x : e.source ↦ e x) := e.continuousOn.domRestrict.measurable
  have hh := (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_image.mpr (hm' hs)
  have hmeas : MeasurableSet (e ⁻¹' s ∩ e.source) := by
    convert hh using 1
    ext x
    simp
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) a hmeas]
  have hset : QuotientAddGroup.mk ⁻¹' (e ⁻¹' s ∩ e.source) ∩ Ioc a (a + 1) =
      coord ⁻¹' (s ∩ e.target) := by
    ext t
    change ((e (t : C) ∈ s ∧ (t : C) ∈ e.source) ∧ t ∈ Ioc a (a + 1)) ↔
      coord t ∈ s ∧ coord t ∈ e.target
    have ht : coord t ∈ e.target ↔ t ∈ Ioo a (a + 1) := by
      rw [chart_target]
      change coord.symm (coord t) ∈ Ioo a (a + 1) ↔ _
      rw [coord.symm_apply_apply]
    have hcoe : e.symm (coord t) = (t : C) := by simp [e, chart_symm]
    constructor
    · rintro ⟨⟨hs', he⟩, hlt, hle⟩
      have hne : t ≠ a + 1 := by
        intro h
        rw [h, chart_source, AddCircle.coe_add_period] at he
        exact he (mem_singleton _)
      have ht' := ht.mpr ⟨hlt, lt_of_le_of_ne hle hne⟩
      exact ⟨by simpa only [← hcoe, e.right_inv ht'] using hs', ht'⟩
    · rintro ⟨hs', ht'⟩
      rw [← hcoe]
      exact ⟨⟨by rwa [e.right_inv ht'], e.map_target ht'⟩,
        Ioo_subset_Ioc_self (ht.mp ht')⟩
  rw [hset]
  exact (volume_preserving_funUnique (Fin 1) ℝ).symm.measure_preimage
    (hs.inter e.open_target.measurableSet).nullMeasurableSet

private theorem coord_symm_single (i : Fin 1) : coord.symm (Pi.single i 1) = 1 := by
  have : i = 0 := Subsingleton.elim _ _
  subst i
  change (Pi.single (0 : Fin 1) 1 : E) 0 = 1
  exact Pi.single_eq_same _ _

private theorem local_fderiv (u : S) (y : E) (i : Fin 1) :
    fderiv ℝ (fun z : E ↦ u.val (coord.symm z : C)) y (Pi.single i 1) =
      deriv (lift u.val) (coord.symm y) := by
  have hd : DifferentiableAt ℝ (lift u.val) (coord.symm y) :=
    (lift_smooth u).differentiable (by simp) (coord.symm y)
  rw [show (fun z : E ↦ u.val (coord.symm z : C)) = lift u.val ∘ coord.symm by rfl,
    (hd.hasDerivAt.hasFDerivAt.comp y coord.symm.hasFDerivAt).fderiv]
  simp [coord_symm_single]

private theorem A_repr (u : S) (n : ℤ) :
    fourierBasis.repr (j (A u)) n = (eig n : ℂ) * fourierBasis.repr (j u) n :=
  ZetaDiagonal.repr_eq A j fourierBasis mode eig j_mode mode_eigen (fun f ↦ A_sym f u) n

private theorem A_bijective : Function.Bijective A := by
  refine ⟨fun u v h ↦ j_injective (fourierBasis.repr.injective ?_), A_surjective⟩
  ext n
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ZetaContinuation.shift_nonzero n))
  rw [← A_repr, ← A_repr, h]

end OMA.ZetaCircle

namespace OMA.ZetaCircle

open OMA.S_mo_263086 Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff InnerProductSpace Topology

universe uM uF uV uH

private abbrev LC := ULift.{uM} C
private abbrev LF := ULift.{uF} ℂ
private abbrev LV (_ : LC.{uM}) := ULift.{uV} ℂ
private abbrev LH := ULift.{uH} Hil

private instance liftedInner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    InnerProductSpace ℂ (ULift K) where
  inner x y := ⟪x.down, y.down⟫_ℂ
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private instance : FiniteDimensional ℂ LF.{uF} :=
  (LinearIsometryEquiv.ulift (R := ℂ) (E := ℂ)).toLinearEquiv.symm.finiteDimensional

private def lchart (a : ℝ) : OpenPartialHomeomorph LC.{uM} E :=
  Homeomorph.ulift.transOpenPartialHomeomorph (chart a)

private instance : ChartedSpace E LC.{uM} where
  atlas := range lchart
  chartAt x := lchart (repr x.down - 1 / 2)
  mem_chart_source x := mem_chart_source E x.down
  chart_mem_atlas _ := mem_range_self _

private instance : IsManifold (𝓘(ℝ, E)) ∞ LC.{uM} := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  change ContDiffOn ℝ ∞ (fun y ↦ chart b ((chart a).symm y))
    ((chart a).symm.trans (chart b)).source
  intro y hy
  obtain ⟨c, hc⟩ := transition a b y hy
  exact (contDiff_id.add contDiff_const).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (hc.filter_mono nhdsWithin_le_nhds).symm hc.symm.eq_of_nhds

private def lprod : TotalSpace LF.{uF} LV.{uM,uV} ≃ (LC.{uM} × LF.{uF}) where
  toFun p := (p.proj, ULift.up p.snd.down)
  invFun p := ⟨p.1, ULift.up p.2.down⟩
  left_inv := by rintro ⟨x, ⟨v⟩⟩; rfl
  right_inv := by rintro ⟨x, ⟨v⟩⟩; rfl

private instance : TopologicalSpace (TotalSpace LF.{uF} LV.{uM,uV}) :=
  TopologicalSpace.induced lprod inferInstance

private def lhomeo : TotalSpace LF.{uF} LV.{uM,uV} ≃ₜ (LC.{uM} × LF.{uF}) :=
  lprod.toHomeomorphOfIsInducing ⟨rfl⟩

private def ltriv : Trivialization LF.{uF} (π LF.{uF} LV.{uM,uV}) where
  toOpenPartialHomeomorph := lhomeo.toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

private instance : FiberBundle LF.{uF} LV.{uM,uV} where
  trivializationAtlas' := {ltriv}
  trivializationAt' _ := ltriv
  mem_baseSet_trivializationAt' := mem_univ
  trivialization_mem_atlas' _ := mem_singleton _
  totalSpaceMk_isInducing' x := by
    let e : (ULift.{uV} ℂ) ≃ₜ LF.{uF} := Homeomorph.ulift.trans Homeomorph.ulift.symm
    exact lhomeo.symm.isInducing.comp ((Topology.isInducing_const_prod (x := x)).mpr e.isInducing)

private instance : (ltriv.{uM,uF,uV}).IsLinear ℂ where
  linear _ _ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem ltriv_symm (x : LC.{uM}) (v : LF.{uF}) :
    (ltriv.{uM,uF,uV}).symm x v = ULift.up v.down := by
  rw [Trivialization.symm_apply _ (mem_univ _) v]
  rfl

private instance : VectorBundle ℂ LF.{uF} LV.{uM,uV} where
  trivialization_linear' e he := by
    rw [show e = ltriv from he.out]
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    obtain rfl : e = ltriv := he.out
    obtain rfl : e' = ltriv := he'.out
    have h (x : LC.{uM}) : (ltriv.{uM,uF,uV}).coordChangeL ℂ ltriv x =
        ContinuousLinearEquiv.refl ℂ LF.{uF} := by
      ext v
      rw [Trivialization.coordChangeL_apply']
      · rfl
      · exact ⟨mem_univ _, mem_univ _⟩
    exact (continuousOn_const (c := ContinuousLinearMap.id ℂ LF)).congr
      (fun x _ ↦ congrArg (fun e : LF ≃L[ℂ] LF ↦ e.toContinuousLinearMap) (h x))

private theorem lSmoothBundle : IsSmoothBundle 1 LF.{uF} LV.{uM,uV} := by
  intro e e' he he'
  obtain rfl : e = ltriv := he.out
  obtain rfl : e' = ltriv := he'.out
  have h (x : LC.{uM}) : (ltriv.{uM,uF,uV}).coordChangeL ℂ ltriv x =
      ContinuousLinearEquiv.refl ℂ LF.{uF} := by
    ext v
    rw [Trivialization.coordChangeL_apply']
    · rfl
    · exact ⟨mem_univ _, mem_univ _⟩
  exact (contMDiffOn_const (c := ContinuousLinearMap.id ℂ LF)).congr
    (fun x _ ↦ congrArg (fun e : LF ≃L[ℂ] LF ↦ e.toContinuousLinearMap) (h x))

private theorem ltr (x p : LC.{uM}) (v : LV.{uM,uV} p) :
    (trivializationAt LF.{uF} LV.{uM,uV} x).linearMapAt ℂ p v = ULift.up v.down := by
  rw [Trivialization.coe_linearMapAt_of_mem _ (mem_univ _)]
  rfl

private theorem ltr_inv (x p : LC.{uM}) (v : LF.{uF}) :
    (trivializationAt LF.{uF} LV.{uM,uV} x).symmₗ ℂ p v = ULift.up v.down := by
  rw [Trivialization.symmₗ_apply _ (mem_univ _) v]
  exact ltriv_symm p v

private abbrev LS := SmoothSections 1 LF.{uF} LV.{uM,uV}

private def lUp : ℂ ≃L[ℝ] LF.{uF} :=
  (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := ℂ)).symm

private theorem lchartAt_symm (x : LC.{uM}) (y : E) :
    (chartAt E x).symm y = ULift.up (coord.symm y : C) := rfl

private theorem lchartAt_target (x : LC.{uM}) :
    (chartAt E x).target = (chartAt E x.down).target := rfl

private theorem ltr_base (x : LC.{uM}) :
    (trivializationAt LF.{uF} LV.{uM,uV} x).baseSet = univ := rfl

private theorem ctr_base (x : C) : (trivializationAt ℂ V x).baseSet = univ := rfl

private theorem ctr (x p : C) : (trivializationAt ℂ V x).linearMapAt ℂ p = LinearMap.id :=
  Bundle.Trivial.linearMapAt_trivialization ℂ C ℂ p

private theorem lSmooth_iff (f : ∀ x : LC.{uM}, LV.{uM,uV} x) :
    f ∈ LS.{uM,uF,uV} ↔ (fun x : C ↦ (f (ULift.up x)).down) ∈ S := by
  constructor
  · intro hf x
    have h₁ := hf (ULift.up x)
    dsimp only at h₁ ⊢
    simp only [ltr, lchartAt_symm, lchartAt_target, ltr_base, preimage_univ, inter_univ] at h₁
    have h₂ := lUp.symm.contDiff.comp_contDiffOn h₁
    change ContDiffOn ℝ ∞ (fun y : E ↦ (f (ULift.up (coord.symm y : C))).down)
      (chartAt E x).target at h₂
    simpa only [chartAt_symm, Function.comp_def, ctr,
      LinearMap.id_apply, ctr_base, preimage_univ, inter_univ] using h₂
  · intro hf x
    have h₁ := hf x.down
    dsimp only at h₁ ⊢
    simp only [chartAt_symm, ctr,
      LinearMap.id_apply, ctr_base, preimage_univ, inter_univ] at h₁
    simp only [ltr, lchartAt_symm, lchartAt_target, ltr_base, preimage_univ, inter_univ]
    exact lUp.contDiff.comp_contDiffOn h₁

private def lSections : LS.{uM,uF,uV} ≃ₗ[ℂ] S where
  toFun f := ⟨fun x ↦ (f.val (ULift.up x)).down, (lSmooth_iff _).mp f.property⟩
  invFun f := ⟨fun x ↦ ULift.up (f.val x.down), (lSmooth_iff _).mpr f.property⟩
  left_inv f := by apply Subtype.ext; funext x; cases x; rfl
  right_inv f := by apply Subtype.ext; rfl
  map_add' f g := rfl
  map_smul' z f := rfl


private def lhDown : LH.{uH} ≃ₗᵢ[ℂ] Hil := LinearIsometryEquiv.ulift ℂ Hil

private def lj : LS.{uM,uF,uV} →ₗ[ℂ] LH.{uH} :=
  lhDown.symm.toLinearEquiv.toLinearMap.comp (j.comp lSections.toLinearMap)

private def lA : Module.End ℂ LS.{uM,uF,uV} :=
  lSections.symm.toLinearMap.comp (A.comp lSections.toLinearMap)

private theorem lA_eq (f : LS.{uM,uF,uV}) : lSections (lA f) = A (lSections f) :=
  lSections.apply_symm_apply _

private theorem lj_down (f : LS.{uM,uF,uV}) :
    lhDown.{uH} (lj f) = j (lSections f) :=
  lhDown.apply_symm_apply _

private theorem lj_injective : Function.Injective (lj.{uM,uF,uV,uH}) :=
  lhDown.symm.injective.comp (j_injective.comp lSections.injective)

private theorem lj_dense : DenseRange (lj.{uM,uF,uV,uH}) :=
  by
    have hr : range (lj.{uM,uF,uV,uH}) = range (lhDown.symm ∘ j) :=
      (lSections.{uM,uF,uV}).surjective.range_comp (lhDown.{uH}.symm ∘ j)
    rw [DenseRange, hr]
    exact lhDown.symm.surjective.denseRange.comp j_dense lhDown.symm.continuous

private def lb : HilbertBasis ℤ ℂ LH.{uH} :=
  HilbertBasis.ofRepr (lhDown.trans fourierBasis.repr)

private def lv (n : ℤ) : LS.{uM,uF,uV} := lSections.symm (mode n)

private theorem lj_mode (n : ℤ) : lj.{uM,uF,uV,uH} (lv n) = lb n := by
  apply lhDown.injective
  rw [lj_down]
  change j (lSections.{uM,uF,uV} (lSections.{uM,uF,uV}.symm (mode n))) =
    fourierBasis n
  rw [LinearEquiv.apply_symm_apply, j_mode]

private theorem lmode_eigen (n : ℤ) : lA (lv.{uM,uF,uV} n) = (eig n : ℂ) • lv n := by
  apply lSections.injective
  simp [lA_eq, lv, mode_eigen]

private theorem lA_sym (f g : LS.{uM,uF,uV}) :
    ⟪lj.{uM,uF,uV,uH} (lA f), lj.{uM,uF,uV,uH} g⟫_ℂ =
      ⟪lj.{uM,uF,uV,uH} f, lj.{uM,uF,uV,uH} (lA g)⟫_ℂ := by
  change ⟪lhDown.{uH} (lj (lA f)), lhDown.{uH} (lj g)⟫_ℂ =
    ⟪lhDown.{uH} (lj f), lhDown.{uH} (lj (lA g))⟫_ℂ
  simp only [lj_down, lA_eq, A_sym]

private theorem lA_selfAdjoint : HasSelfAdjointClosure (lj.{uM,uF,uV,uH}) lA :=
  ZetaDiagonal.graph_closure (lA.{uM,uF,uV}) (lj.{uM,uF,uV,uH}) lb (lv.{uM,uF,uV}) eig
    (lj_mode.{uM,uF,uV,uH}) (lmode_eigen.{uM,uF,uV}) (lA_sym.{uM,uF,uV,uH})

private theorem lA_bijective : Function.Bijective (lA.{uM,uF,uV}) :=
  lSections.symm.bijective.comp (A_bijective.comp lSections.bijective)

private theorem lA_repr (f : LS.{uM,uF,uV}) (n : ℤ) :
    (lb.{uH}).repr (lj (lA f)) n = (eig n : ℂ) * (lb.{uH}).repr (lj.{uM,uF,uV,uH} f) n :=
  ZetaDiagonal.repr_eq (lA.{uM,uF,uV}) (lj.{uM,uF,uV,uH}) lb (lv.{uM,uF,uV}) eig
    (lj_mode.{uM,uF,uV,uH}) (lmode_eigen.{uM,uF,uV}) (fun g ↦ lA_sym.{uM,uF,uV,uH} g f) n

private theorem lsquare_mode (n : ℤ) :
    (lA * lA) (lv.{uM,uF,uV} n) = ((eig n ^ 2 : ℝ) : ℂ) • lv n := by
  change lA (lA (lv n)) = _
  rw [lmode_eigen, map_smul, lmode_eigen, smul_smul, Complex.ofReal_pow, pow_two]

private theorem lsquare_repr (f : LS.{uM,uF,uV}) (n : ℤ) :
    (lb.{uH}).repr (lj ((lA * lA) f)) n = ((eig n ^ 2 : ℝ) : ℂ) * (lb.{uH}).repr (lj.{uM,uF,uV,uH} f) n := by
  change (lb.{uH}).repr (lj.{uM,uF,uV,uH} (lA (lA f))) n = _
  rw [lA_repr.{uM,uF,uV,uH}, lA_repr.{uM,uF,uV,uH}, Complex.ofReal_pow, pow_two, mul_assoc]

private theorem lA_det :
    HasZetaDeterminant (lA.{uM,uF,uV}) (Complex.exp (-deriv ZetaContinuation.ζ 0)) := by
  let hs := ZetaDiagonal.spectral_sum lA (lj.{uM,uF,uV,0}) lb (lv.{uM,uF,uV}) eig (lj_mode.{uM,uF,uV,0}) (lj_injective.{uM,uF,uV,0})
    (lmode_eigen.{uM,uF,uV}) (lA_repr.{uM,uF,uV,0}) ZetaContinuation.shift_inj ZetaContinuation.shift_nonzero
  refine ⟨lA_bijective, (hs fun _ ↦ 0).1, ZetaContinuation.ζ, 1, 1, zero_lt_one, zero_lt_one,
    fun s _ ↦ ZetaContinuation.ζ_meromorphic s, ZetaContinuation.ζ_analytic, ?_, rfl⟩
  intro s h
  exact (hs fun r ↦ (r : ℂ) ^ (-s)).2 _ (ZetaContinuation.ζ_sum h)

private theorem lsquare_det :
    HasZetaDeterminant (lA.{uM,uF,uV} * lA) (Complex.exp (-deriv ZetaContinuation.ζ₂ 0)) := by
  let hs := ZetaDiagonal.spectral_sum (lA * lA) (lj.{uM,uF,uV,0}) lb (lv.{uM,uF,uV}) (fun n ↦ eig n ^ 2)
    (lj_mode.{uM,uF,uV,0}) (lj_injective.{uM,uF,uV,0}) (lsquare_mode.{uM,uF,uV}) (lsquare_repr.{uM,uF,uV,0}) ZetaContinuation.square_inj
    (fun n ↦ pow_ne_zero _ (ZetaContinuation.shift_nonzero n))
  refine ⟨lA_bijective.comp lA_bijective, (hs fun _ ↦ 0).1, ZetaContinuation.ζ₂, 1, 1,
    zero_lt_one, zero_lt_one, fun s _ ↦ ZetaContinuation.ζ₂_meromorphic s,
    ZetaContinuation.ζ₂_analytic, ?_, rfl⟩
  intro s h
  exact (hs fun r ↦ (r : ℂ) ^ (-s)).2 _ (ZetaContinuation.ζ₂_sum h)


private def lμ : Measure LC.{uM} :=
  μ.map (MeasurableEquiv.ulift.symm : C ≃ᵐ LC)

private theorem lchart_measure (a : ℝ) :
    Measure.map (lchart.{uM} a) (lμ.{uM}.restrict (lchart.{uM} a).source) =
      (volume.withDensity (fun _ : E ↦ ENNReal.ofReal 1)).restrict (lchart.{uM} a).target := by
  let e : C ≃ᵐ LC.{uM} := MeasurableEquiv.ulift.symm
  change Measure.map (lchart a) ((μ.map e).restrict (lchart a).source) = _
  rw [e.measurableEmbedding.restrict_map]
  have hs : e ⁻¹' (lchart a).source = (chart a).source := rfl
  rw [hs]
  have hb : AEMeasurable (chart a) (μ.restrict (chart a).source) :=
    (chart a).continuousOn.aemeasurable (chart a).open_source.measurableSet
  have hl : AEMeasurable (lchart a) ((μ.restrict (chart a).source).map e) :=
    e.measurableEmbedding.aemeasurable_map_iff.mpr hb
  rw [hl.map_map_of_aemeasurable e.measurable.aemeasurable]
  change Measure.map (chart a) (μ.restrict (chart a).source) =
    (volume.withDensity (fun _ : E ↦ ENNReal.ofReal 1)).restrict (chart a).target
  simpa using chart_measure a

private theorem lj_L2 : IsL2Realization lμ (lj.{uM,uF,uV,uH}) := by
  refine ⟨lj_injective, lj_dense, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fun _ ↦ 1, contDiffOn_const, fun _ _ ↦ zero_lt_one,
      lchart_measure (repr x.down - 1 / 2)⟩
  · intro x u v
    dsimp only
    simp only [ltr_inv]
    exact contDiffOn_const
  · intro u v
    change ⟪lhDown.{uH} (lj u), lhDown.{uH} (lj v)⟫_ℂ =
      ∫ x, ⟪(u.val x).down, (v.val x).down⟫_ℂ ∂lμ
    rw [lj_down, lj_down, j_inner]
    exact (integral_map_equiv (μ := μ) (MeasurableEquiv.ulift.symm : C ≃ᵐ LC)
      (fun x ↦ ⟪(u.val x).down, (v.val x).down⟫_ℂ)).symm

private theorem lA_elliptic : IsEllipticDifferential (lA.{uM,uF,uV}) := by
  refine ⟨1, by decide, fun x ↦ ?_⟩
  let coeff (k : Fin (1 + 1)) (_ : Fin k.val → Fin 1) (_ : E) : LF.{uF} →L[ℂ] LF.{uF} :=
    (if k = 0 then (1 / 4 : ℂ) else omega⁻¹) • ContinuousLinearMap.id ℂ LF
  refine ⟨coeff, fun _ _ ↦ contDiffOn_const, ?_, ?_⟩
  · intro y hy u
    dsimp only
    simp only [ltr, lchartAt_symm]
    let f := fun z : E ↦ (lSections u).val (coord.symm z : C)
    change lUp ((lSections (lA u)).val (coord.symm y : C)) =
      ∑ k : Fin (1 + 1), ∑ i : Fin k.val → Fin 1,
        coeff k i y (iteratedFDeriv ℝ k.val (lUp ∘ f) y (fun j ↦ Pi.single (i j) 1))
    rw [lA_eq, Fin.sum_univ_two]
    simp only [Fintype.sum_unique, Fin.val_zero, Fin.val_one, Nat.reduceAdd,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, lUp.comp_fderiv]
    unfold f
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [local_fderiv, A_coe]
    apply ULift.down_injective
    change _ + _ = _ + _
    simp [coeff, lUp, lift, add_comm]
    rfl
  · intro y hy ξ hξ
    have h : ξ 0 ≠ 0 := by
      intro hz
      apply hξ
      funext i
      rwa [show i = 0 from Subsingleton.elim _ _]
    have hc : (ξ 0 : ℂ) * omega⁻¹ ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr h) (inv_ne_zero omega_ne)
    change Function.Bijective _
    simp only [coeff, Fintype.sum_unique, Fin.prod_univ_one, smul_smul,
      show Fin.last 1 ≠ 0 from by decide, if_false]
    exact (isUnit_iff_ne_zero.mpr hc).smul_bijective

end OMA.ZetaCircle

open OMA.ZetaCircle in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263086.main) := by
  intro h
  exact ZetaContinuation.determinants_ne
    (h (d := 1) (M := LC) (F := LF) (V := LV) (H := LH)
      lSmoothBundle lμ lj lA lA lj_L2 lA_elliptic lA_elliptic lA_selfAdjoint lA_selfAdjoint
      (Commute.refl _) _ _ _ lA_det lA_det lsquare_det)
