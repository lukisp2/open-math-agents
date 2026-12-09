import Mathlib

/- Copyright 2026 lukisp2. Apache-2.0.
Prepared with Codex; supporting lemmas built on Mathlib.
These formalize scalar iteration, trace monotonicity, block-root error and
abstract quadratic perturbation. They do not formalize the Schur decomposition,
interval implementation, or complete security theorem. -/
namespace BB84Certificate

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The normalized scalar Newton--Schulz update stays below one and increases. -/
theorem scalar_step {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ t * (3 - t^2) / 2 ∧
    t * (3 - t^2) / 2 ≤ 1 ∧
    t ≤ t * (3 - t^2) / 2 := by
  have hsq : t^2 ≤ 1 := by nlinarith
  have hprod := mul_nonneg h0 (show 0 ≤ 1-t^2 by linarith)
  have hfact := mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ t+2 by linarith)
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- The inverse-root polynomial used by the coupled iteration. -/
def invRootPoly (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => invRootPoly a k * (3-a*(invRootPoly a k)^2)/2

/-- Every finite iterate has normalized value in [0,1]. No convergence is assumed. -/
theorem normalized_iterate {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    0 ≤ Real.sqrt a * invRootPoly a k ∧ Real.sqrt a * invRootPoly a k ≤ 1 := by
  induction k with
  | zero =>
      simpa [invRootPoly] using
        And.intro (Real.sqrt_nonneg a) (Real.sqrt_le_one.mpr ha1)
  | succ k ih =>
      have hs := scalar_step ih.1 ih.2
      have heq : Real.sqrt a * invRootPoly a (k+1) =
          (Real.sqrt a * invRootPoly a k) *
          (3-(Real.sqrt a * invRootPoly a k)^2)/2 := by
        simp only [invRootPoly, mul_pow, Real.sq_sqrt ha]
        ring
      rw [heq]
      exact ⟨hs.1, hs.2.1⟩

/-- The finite root polynomial is a nonnegative lower approximation to sqrt(a). -/
theorem root_iterate_bounds {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    0 ≤ a * invRootPoly a k ∧ a * invRootPoly a k ≤ Real.sqrt a := by
  have h := normalized_iterate ha ha1 k
  have hid : a * invRootPoly a k = Real.sqrt a * (Real.sqrt a * invRootPoly a k) := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt ha]
  rw [hid]
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) h.1,
    by simpa using mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg a)⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

@[fun_prop]
theorem continuous_invRootPoly (k : ℕ) : Continuous (fun a : ℝ => invRootPoly a k) := by
  induction k with
  | zero => simpa only [invRootPoly] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  | succ k ih => simp only [invRootPoly]; fun_prop

/-- The scalar lower polynomial lifts to PSD matrix order through functional calculus.
The normalized spectral assumption is explicit. -/
theorem matrix_root_lower {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (hs : ∀ x ∈ spectrum ℝ H, x ≤ 1) (k : ℕ) :
    (cfc (fun x : ℝ => x * invRootPoly x k) H).PosSemidef ∧
    cfc (fun x : ℝ => x * invRootPoly x k) H ≤ CFC.sqrt H := by
  have hself : IsSelfAdjoint H := hH.isHermitian
  have hbound (x : ℝ) (hx : x ∈ spectrum ℝ H) :=
    root_iterate_bounds (spectrum_nonneg_of_nonneg hH.nonneg hx) (hs x hx) k
  constructor
  · exact (cfc_nonneg (fun x hx => (hbound x hx).1)).posSemidef
  · rw [CFC.sqrt_eq_real_sqrt H hH.nonneg, cfcₙ_eq_cfc]
    exact (cfc_le_iff _ _ H).mpr (fun x hx => (hbound x hx).2)

/-- The trace bound used by the power-of-two normalization implies the spectral bound. -/
theorem matrix_root_lower_of_trace {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (ht : H.trace ≤ 1) (k : ℕ) :
    (cfc (fun x : ℝ => x * invRootPoly x k) H).PosSemidef ∧
    cfc (fun x : ℝ => x * invRootPoly x k) H ≤ CFC.sqrt H := by
  apply matrix_root_lower hH _ k
  intro x hx
  rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [hH.isHermitian.trace_eq_sum_eigenvalues] at ht
  exact (Finset.single_le_sum (fun j _ => hH.eigenvalues_nonneg j) (Finset.mem_univ i)).trans ht

/-- The trace of the product of two real positive semidefinite matrices is nonnegative. -/
theorem trace_product_nonneg {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ trace (A * B) := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm] at h
  simpa only [star_eq_conjTranspose] using h

/-- Replacing a PSD matrix by a larger PSD matrix increases this quadratic trace. -/
theorem affinity_mono {Y S J : Matrix n n ℝ}
    (hY : Y.PosSemidef) (hS : S.PosSemidef) (hSY : (S-Y).PosSemidef) :
    trace (Y * J * Y * Jᴴ) ≤ trace (S * J * S * Jᴴ) := by
  have h1 := trace_product_nonneg hSY (hS.mul_mul_conjTranspose_same J)
  have h2 := trace_product_nonneg hY (hSY.mul_mul_conjTranspose_same J)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, ← Matrix.mul_assoc] at h1 h2
  linarith

open scoped ComplexOrder

/-- Complex version needed for Mathlib's C-star operator-monotonicity theorem. -/
theorem trace_product_re_nonneg {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (trace (A*B)).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm] at h
  simpa only [star_eq_conjTranspose] using (Complex.nonneg_iff.mp h).1

/-- The retained-root error is controlled by the off-diagonal square mass.
This is the matrix inequality used in the projection-tail estimate. -/
theorem compression_error {m : Type*} [Fintype m]
    {A T : Matrix n n ℂ} {C : Matrix n m ℂ}
    (hA : A.PosSemidef) (hT : T.PosSemidef)
    (heq : T*T = A*A + C*Cᴴ) :
    (trace ((T-A)*(T-A))).re ≤ (trace (C*Cᴴ)).re := by
  have hsq : A^2 ≤ T^2 := by
    apply Matrix.le_iff.mpr
    simp only [sq, heq, add_sub_cancel_left]
    exact Matrix.posSemidef_self_mul_conjTranspose C
  have hAT : A ≤ T := by
    simpa only [CFC.sqrt_sq A hA.nonneg, CFC.sqrt_sq T hT.nonneg] using
      CFC.sqrt_le_sqrt (A^2) (T^2) hsq
  have hcross := trace_product_re_nonneg hA (Matrix.le_iff.mp hAT)
  have htrace : (trace (T*T)).re = (trace (A*A)).re + (trace (C*Cᴴ)).re := by
    rw [heq, Matrix.trace_add, Complex.add_re]
  have hcomm := congrArg Complex.re (Matrix.trace_mul_comm T A)
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hcross
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

omit [DecidableEq n] in
theorem trace_blocks {m : Type*} [Fintype m]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix m n ℂ) (D : Matrix m m ℂ) :
    trace (Matrix.fromBlocks A B C D) = trace A + trace D := by
  simp [Matrix.trace, Matrix.diag, Matrix.fromBlocks, Fintype.sum_sum_type]

/-- Squared Frobenius error of the block-root approximation is at most
three times the discarded square mass. -/
theorem block_root_error {m : Type*} [Fintype m] [DecidableEq m]
    {A T : Matrix n n ℂ} {C : Matrix n m ℂ} {D : Matrix m m ℂ}
    (hA : A.PosSemidef) (hT : T.PosSemidef) (hD : D.PosSemidef)
    (heq : T*T = A*A + C*Cᴴ) :
    let E := Matrix.fromBlocks (A-T) C Cᴴ D
    (trace (Eᴴ*E)).re ≤ 3 * (trace (Cᴴ*C + D*D)).re := by
  dsimp only
  have hE := (hA.isHermitian.sub hT.isHermitian).fromBlocks (B := C) rfl hD.isHermitian
  rw [hE.eq, Matrix.fromBlocks_multiply, trace_blocks]
  have he := compression_error hA hT heq
  have hneg : (A-T)*(A-T) = (T-A)*(T-A) := by noncomm_ring
  have hd := trace_product_re_nonneg hD hD
  have hc := congrArg Complex.re (Matrix.trace_mul_comm C Cᴴ)
  simp only [Matrix.trace_add, Complex.add_re, hneg]
  linarith

section Perturbation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic affinity changes by at most the sum of norms times root error. -/
theorem quadratic_isometry_perturbation (U : E →ₗᵢ[ℝ] E) (x y : E) :
    |inner ℝ x (U x) - inner ℝ y (U y)| ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  have hid : inner ℝ x (U x) - inner ℝ y (U y) =
      inner ℝ (x-y) (U x) + inner ℝ y (U (x-y)) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [hid]
  calc
    _ ≤ |inner ℝ (x-y) (U x)| + |inner ℝ y (U (x-y))| := abs_add_le _ _
    _ ≤ ‖x-y‖ * ‖U x‖ + ‖y‖ * ‖U (x-y)‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = (‖x‖+‖y‖)*‖x-y‖ := by rw [U.norm_map, U.norm_map]; ring

end Perturbation

#print axioms matrix_root_lower_of_trace
#print axioms matrix_root_lower
#print axioms scalar_step
#print axioms normalized_iterate
#print axioms root_iterate_bounds
#print axioms trace_product_nonneg
#print axioms affinity_mono
#print axioms trace_product_re_nonneg
#print axioms compression_error
#print axioms block_root_error
#print axioms quadratic_isometry_perturbation
end
end BB84Certificate
