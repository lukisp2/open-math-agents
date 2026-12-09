import OMAStatements.S_mo_284192
import Mathlib

/- Shortened from @kent234535, PR #192049. Independent fiber-identification,
coordinate-chart and ambient-sphere comparison lemmas are omitted; the
registered explicit smooth witnesses and Leibniz counterexample are unchanged. -/

open MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold

namespace OMA.S_mo_284192

noncomputable local instance : MeasurableSpace Circle := borel Circle

local instance : BorelSpace Circle := ⟨rfl⟩

private theorem normSq_star (z : ℂ) :
    Complex.normSq (starRingEnd ℂ z) = Complex.normSq z :=
  Complex.normSq_conj z

theorem rotate_hopf (g : Circle) (p : S3) : hopf (rotate g p) = hopf p := by
  have hg : (g : ℂ) * star (g : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  apply Subtype.ext
  apply Prod.ext
  · change 2 * ((g : ℂ) * p.1.1) * star ((g : ℂ) * p.1.2) = 2 * p.1.1 * star p.1.2
    rw [star_mul]
    calc
      _ = ((g : ℂ) * star (g : ℂ)) * (2 * p.1.1 * star p.1.2) := by ring
      _ = _ := by rw [hg, one_mul]
  · change Complex.normSq ((g : ℂ) * p.1.1) - Complex.normSq ((g : ℂ) * p.1.2) =
      Complex.normSq p.1.1 - Complex.normSq p.1.2
    rw [Complex.normSq_mul, Complex.normSq_mul, Circle.normSq_coe, one_mul, one_mul]

theorem hopf_surjective : Function.Surjective hopf := by
  intro y
  let c := y.1.1
  let t := y.1.2
  have hy : Complex.normSq c + t ^ 2 = 1 := y.2
  have ht : -1 ≤ t := (abs_le_of_sq_le_sq' (show t ^ 2 ≤ (1 : ℝ) ^ 2 by
    nlinarith [Complex.normSq_nonneg c]) zero_le_one).1
  by_cases h : t = -1
  · have hc : c = 0 := Complex.normSq_eq_zero.mp (by rw [h] at hy; nlinarith)
    refine ⟨⟨(0, 1), by simp⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change 2 * 0 * star (1 : ℂ) = c
      simp [hc]
    · change Complex.normSq (0 : ℂ) - Complex.normSq (1 : ℂ) = t
      simp [h]
  · let r := Real.sqrt ((1 + t) / 2)
    have hpos : 0 < (1 + t) / 2 := by
      have ht' := lt_of_le_of_ne ht (Ne.symm h)
      linarith
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    have hrsq : r ^ 2 = (1 + t) / 2 := Real.sq_sqrt hpos.le
    let a : ℂ := r
    let b : ℂ := star c / (2 * a)
    have ha : Complex.normSq a = (1 + t) / 2 := by
      change Complex.normSq (r : ℂ) = _
      rw [Complex.normSq_ofReal, ← sq, hrsq]
    have hb : Complex.normSq b = (1 - t) / 2 := by
      dsimp [b]
      rw [Complex.normSq_div, Complex.normSq_mul, ha, normSq_star]
      norm_num
      have hden : 4 * ((1 + t) / 2) ≠ 0 := by positivity
      apply (div_eq_iff hden).2
      nlinarith
    have hab : Complex.normSq a + Complex.normSq b = 1 := by rw [ha, hb]; ring
    have han : a ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hstar_a : star a = a := by simp [a]
    refine ⟨⟨(a, b), hab⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change 2 * a * star b = c
      have hb' : star b = c / (2 * a) := by
        simp [b, star_div₀, star_mul, hstar_a, mul_comm]
      rw [hb']
      exact mul_div_cancel₀ c (mul_ne_zero (by norm_num) han)
    · change Complex.normSq a - Complex.normSq b = t
      rw [ha, hb]
      ring

theorem northChart_eq (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1) :
    northChart u = northChartOn u hu := dif_pos hu

theorem northChart_coords (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1) :
    northCoordinates (northChart u) = u := by
  rw [northChart_eq u hu]
  rfl

theorem northChart_eventually :
    ∀ᶠ u : ℝ × ℝ in 𝓝 0, u.1 ^ 2 + u.2 ^ 2 < 1 := by
  have h : Continuous (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) := by fun_prop
  have hzero : ContinuousAt (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) 0 := h.continuousAt
  have hsmall : ∀ᶠ v : ℝ in 𝓝 ((fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) 0), v < 1 :=
    Iio_mem_nhds (by norm_num)
  exact hzero.eventually hsmall

theorem northChart_smoothAt :
    ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => (northChart u).1) 0 := by
  let graph : ℝ × ℝ → ℂ × ℝ := fun u =>
    (Complex.ofRealCLM u.1 + Complex.I * Complex.ofRealCLM u.2,
      Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)))
  have hsmooth : ContDiffAt ℝ ∞ graph 0 := by
    unfold graph
    fun_prop (disch := norm_num)
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [northChart_eventually] with u hu
  rw [northChart_eq u hu.le]
  apply Prod.ext
  · apply Complex.ext <;> simp [graph, northChartOn, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
  · rfl

theorem northPartial_re :
    northPartial (fun p => p.1.1.re) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
  apply HasFDerivAt.fderiv
  refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [northChart_eventually] with u hu
  exact congrArg Prod.fst (northChart_coords u hu.le)

theorem northPartial_im :
    northPartial (fun p => p.1.1.im) = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  apply HasFDerivAt.fderiv
  refine (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [northChart_eventually] with u hu
  exact congrArg Prod.snd (northChart_coords u hu.le)

theorem northTangent_re (u : ℝ × ℝ) : (northTangent u).1.re = u.1 := by
  let coord := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have h := (coord.hasFDerivAt.comp 0
    ((northChart_smoothAt.differentiableAt (by simp)).hasFDerivAt)).fderiv
  change northPartial (fun p : S2 => p.1.1.re) = coord.comp northTangent at h
  rw [northPartial_re] at h
  exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) h).symm

theorem northTangent_im (u : ℝ × ℝ) : (northTangent u).1.im = u.2 := by
  let coord := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have h := (coord.hasFDerivAt.comp 0
    ((northChart_smoothAt.differentiableAt (by simp)).hasFDerivAt)).fderiv
  change northPartial (fun p : S2 => p.1.1.im) = coord.comp northTangent at h
  rw [northPartial_im] at h
  exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) h).symm

theorem northAreaCoefficient_eq_one : northAreaCoefficient = 1 := by
  simp [northAreaCoefficient, sphereArea, north, northTangent_re, northTangent_im]

theorem areaPoisson_re_im :
    areaPoissonAtNorth (fun p => p.1.1.re) (fun p => p.1.1.im) = 1 := by
  simp [areaPoissonAtNorth, northJacobian, northPartial_re, northPartial_im,
    northAreaCoefficient_eq_one]

theorem areaPoisson_zero_right (f : S2 → ℝ) : areaPoissonAtNorth f (fun _ => 0) = 0 := by
  simp [areaPoissonAtNorth, northJacobian, northPartial, Function.comp_def]

local instance : Measure.IsMulLeftInvariant circleProbability := by
  unfold circleProbability
  infer_instance

theorem circleProbability_univ : circleProbability Set.univ = 1 := by
  simpa [circleProbability] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Circle)))


theorem hopfSection_hopf (b : S2) : hopf (hopfSection b) = b := by
  unfold hopfSection
  exact Classical.epsilon_spec (hopf_surjective b)

theorem fiberAverage_basic (f : S2 → ℝ) :
    fiberAverage (f ∘ hopf) = f := by
  funext b
  simp only [fiberAverage, Function.comp_apply, rotate_hopf, hopfSection_hopf, integral_const,
    Measure.real_def, circleProbability_univ, ENNReal.toReal_one, one_smul]

def realWitness (p : S3) : ℝ := ((hopf p).1.1).re

def imagWitness (p : S3) : ℝ := ((hopf p).1.1).im

def oddWitness (p : S3) : ℝ := p.1.1.re

theorem realWitness_smooth : SphereSmooth realWitness := by
  refine ⟨fun z => Complex.reCLM (2 * z.1 * Complex.conjCLE z.2), by fun_prop, ?_⟩
  intro p
  rfl

theorem imagWitness_smooth : SphereSmooth imagWitness := by
  refine ⟨fun z => Complex.imCLM (2 * z.1 * Complex.conjCLE z.2), by fun_prop, ?_⟩
  intro p
  rfl

theorem oddWitness_smooth : SphereSmooth oddWitness := by
  exact ⟨fun z => Complex.reCLM z.1, by fun_prop, fun _ => rfl⟩

theorem rotate_neg_one_odd (a : Circle) (p : S3) :
    oddWitness (rotate ((-(1 : Circle)) * a) p) = -oddWitness (rotate a p) := by
  change (((((-(1 : Circle)) * a : Circle) : ℂ) * p.1.1).re) =
    -((a : ℂ) * p.1.1).re
  simp [neg_mul]

theorem fiberAverage_odd :
    fiberAverage oddWitness = fun _ => 0 := by
  funext b
  unfold fiberAverage
  exact MeasureTheory.integral_eq_zero_of_mul_left_eq_neg
    (g := -(1 : Circle)) (fun a => rotate_neg_one_odd a (hopfSection b))

theorem fiberAverage_imag_mul_odd :
    fiberAverage (fun p => imagWitness p * oddWitness p) = fun _ => 0 := by
  funext b
  unfold fiberAverage
  apply MeasureTheory.integral_eq_zero_of_mul_left_eq_neg (g := -(1 : Circle))
  intro a
  change imagWitness (rotate ((-(1 : Circle)) * a) (hopfSection b)) *
    oddWitness (rotate ((-(1 : Circle)) * a) (hopfSection b)) =
    -(imagWitness (rotate a (hopfSection b)) * oddWitness (rotate a (hopfSection b)))
  simp only [imagWitness, rotate_hopf, rotate_neg_one_odd, mul_neg]

end OMA.S_mo_284192

open OMA.S_mo_284192

theorem OMA.solution : type_of% @OMA.S_mo_284192.main := by
  refine ⟨realWitness, imagWitness, oddWitness, realWitness_smooth, imagWitness_smooth,
    oddWitness_smooth, ?_⟩
  have hreal : fiberAverage realWitness = fun p => p.1.1.re :=
    fiberAverage_basic (fun p : S2 => p.1.1.re)
  have himag : fiberAverage imagWitness = fun p => p.1.1.im :=
    fiberAverage_basic (fun p : S2 => p.1.1.im)
  have hp : oddWitness sourcePole = 1 := by simp [oddWitness, sourcePole]
  simp [liftedBracketAtPole, fiberAverage_imag_mul_odd, fiberAverage_odd, hreal, himag,
    areaPoisson_zero_right, areaPoisson_re_im, hp]
