/- Shorter-proof maintenance by lukisp2 with Codex, 2026-12-09.
Original construction: kent234535, identical main/open PR #195738 proof blob f83c8194b5bc2c39436653dc19b9f66268942948.
Only unused helper declarations and their unused dependencies were removed.
The registered target and its construction are unchanged. -/
import OMAStatements.S_mo_427087

namespace OMA.S_mo_427087

open PowerSeries
open scoped Matrix

noncomputable section

private def d : ℂ := 2 * Real.pi * Complex.I

private def a : Affine := (0, d)
private def b : Affine := (0, -d)
private def c : Affine := (1, d)

private theorem d_ne : d ≠ 0 := by
  unfold d
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private theorem exp_neg_d : Complex.exp (-d) = 1 := by
  rw [Complex.exp_neg, d, Complex.exp_two_pi_mul_I, inv_one]

private theorem scalarExp_zero : scalarExp 0 = 1 := by
  simp [scalarExp, PowerSeries.rescale_zero]

private theorem scalarExp_mul_neg (z : ℂ) : scalarExp z * scalarExp (-z) = 1 := by
  rw [scalarExp, scalarExp, exp_mul_exp_eq_exp_add, add_neg_cancel]
  exact scalarExp_zero

private theorem exp_sub_one (z : ℂ) :
    scalarExp z - 1 = C z * integratedExp z := by
  ext n
  cases n with
  | zero =>
    simp only [map_sub, scalarExp, coeff_rescale, pow_zero, one_mul, coeff_exp,
      Nat.factorial_zero, Nat.cast_one, div_one, map_one, coeff_one, if_true, sub_self,
      coeff_C_mul, integratedExp, coeff_mk, mul_zero]
  | succ n =>
    simp only [map_sub, scalarExp, coeff_rescale, coeff_exp, coeff_one, Nat.succ_ne_zero,
      if_false, sub_zero, coeff_C_mul, integratedExp, coeff_mk, Nat.succ_sub_one]
    simp [pow_succ, div_eq_mul_inv, mul_comm, mul_assoc]

private theorem letterExp_zero : letterExp (0 : Affine) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [letterExp, scalarExp_zero]

private theorem delta_ab : delta a b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [delta, a, b, letterExp, scalarExp_mul_neg]

private theorem delta_bc :
    delta b c =
      !![0, -(scalarExp (-d) * integratedExp d), scalarExp (-d) * X;
         0, 0, 0;
         0, 0, 0] := by
  have hh := scalarExp_mul_neg (-d)
  rw [neg_neg] at hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [delta, b, c, letterExp, hh]

private theorem delta_bc_sq : delta b c ^ 2 = 0 := by
  rw [delta_bc, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem delta_a_zero_eq : delta a 0 = letterExp a - 1 := by
  rw [delta, letterExp_zero, mul_one]

private theorem delta_zero_c_eq : delta 0 c = letterExp c - 1 := by
  rw [delta, letterExp_zero, one_mul]

private theorem delta_a_zero (i : Fin 3) :
    delta a 0 i 2 = if i = 1 then C d * X else 0 := by
  rw [delta_a_zero_eq]
  fin_cases i <;> simp [a, letterExp]

private theorem delta_zero_c (i : Fin 3) :
    delta 0 c i 2 = if i = 0 then X else if i = 1 then C d * X else 0 := by
  rw [delta_zero_c_eq]
  fin_cases i <;> simp [c, letterExp]

private theorem delta_a_zero_sq (i : Fin 3) : (delta a 0 ^ 2) i 2 = 0 := by
  rw [delta_a_zero_eq, pow_two]
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, a, letterExp, Matrix.one_apply]

private theorem delta_zero_c_sq (i : Fin 3) : (delta 0 c ^ 2) i 2 = 0 := by
  rw [delta_zero_c_eq, pow_two]
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, c, letterExp, Matrix.one_apply,
      exp_sub_one] <;> ring

private theorem column_vanishes (M : Matrix (Fin 3) (Fin 3) (PowerSeries ℂ))
    (h : ∀ i, (M ^ 2) i 2 = 0) (k : ℕ) (i : Fin 3) :
    (M ^ (k + 2)) i 2 = 0 := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih =>
    rw [show k.succ + 2 = (k + 2) + 1 by omega, pow_succ', Matrix.mul_apply]
    simp only [ih, mul_zero, Finset.sum_const_zero]

private theorem coeff_sum_C_X (z : ℂ) :
    HasSum (fun n : ℕ => coeff (n + 1) (C z * X) / (n + 1 : ℂ)) z := by
  have hf : (fun n : ℕ => coeff (n + 1) (C z * X) / (n + 1 : ℂ)) =
      (fun n : ℕ => if n = 0 then z else 0) := by
    funext n
    cases n <;> simp [coeff_C]
  rw [hf]
  exact hasSum_ite_eq 0 z

private theorem coeff_sum_scalarExp_X :
    HasSum (fun n : ℕ => coeff (n + 1) (scalarExp (-d) * X) / (n + 1 : ℂ)) 0 := by
  have he : HasSum (fun n : ℕ => (-d) ^ n / (n.factorial : ℂ)) 1 := by
    rw [← exp_neg_d, Complex.exp_eq_exp_ℂ]
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-d))
  have htail : HasSum (fun n : ℕ => (-d) ^ (n + 1) / ((n + 1).factorial : ℂ)) 0 := by
    have he' : HasSum (fun n : ℕ => (-d) ^ n / (n.factorial : ℂ))
        (0 + ∑ n ∈ Finset.range 1, (-d) ^ n / (n.factorial : ℂ)) := by
      simpa using he
    exact (hasSum_nat_add_iff 1).2 he'
  have hscaled := htail.div_const (-d)
  rw [zero_div] at hscaled
  have hf : (fun n : ℕ => coeff (n + 1) (scalarExp (-d) * X) / (n + 1 : ℂ)) =
      (fun n : ℕ => (-d) ^ (n + 1) / ((n + 1).factorial : ℂ) / (-d)) := by
    funext n
    rw [show (X : PowerSeries ℂ) = X ^ 1 by simp, coeff_mul_X_pow]
    simp only [scalarExp, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp [d_ne]
  rw [hf]
  exact hscaled

private theorem affine_from_column (x y z : Affine)
    (hzero : ∀ i, (delta x y ^ 2) i 2 = 0)
    (hfirst : HasSum (degreeTerm x y 0 0) z.1)
    (hsecond : HasSum (degreeTerm x y 0 1) z.2) :
    HasAffineBCH x y z := by
  have hd (k : ℕ) (i : Fin 3) : degreeTerm x y (k + 1) i = fun _ => 0 := by
    funext n
    simp [degreeTerm, column_vanishes (delta x y) hzero k i]
  have hh (i : Fin 3) (w : ℂ) (h : HasSum (degreeTerm x y 0 i) w) :
      (∀ k, Summable (degreeTerm x y k i)) ∧ HasSum (fun k => outerTerm x y k i) w := by
    constructor
    · intro k
      cases k with
      | zero => exact h.summable
      | succ k => simpa only [hd] using (summable_zero : Summable fun _ : ℕ => (0 : ℂ))
    · have hf : (fun k => outerTerm x y k i) = fun k => if k = 0 then w else 0 := by
        funext k
        cases k <;> simp [outerTerm, hd, h.tsum_eq]
      rw [hf]
      exact hasSum_ite_eq 0 w
  exact ⟨(hh 0 _ hfirst).1, (hh 1 _ hsecond).1, (hh 0 _ hfirst).2, (hh 1 _ hsecond).2⟩

private theorem degreeTerm_first (x y : Affine) (i : Fin 3) :
    degreeTerm x y 0 i = fun n => coeff (n + 1) (delta x y i 2) / (n + 1 : ℂ) := by
  funext n
  simp [degreeTerm]

private theorem ab_sums : HasAffineBCH a b 0 := by
  apply affine_from_column
  · simp [delta_ab]
  · simp [degreeTerm_first, delta_ab]
  · simp [degreeTerm_first, delta_ab]

private theorem bc_sums : HasAffineBCH b c 0 := by
  apply affine_from_column
  · simp [delta_bc_sq]
  · simpa [degreeTerm_first, delta_bc] using coeff_sum_scalarExp_X
  · simp [degreeTerm_first, delta_bc]

private theorem a_zero_sums : HasAffineBCH a 0 a := by
  apply affine_from_column
  · exact delta_a_zero_sq
  · rw [degreeTerm_first, delta_a_zero]
    simp [a]
  · rw [degreeTerm_first, delta_a_zero]
    simpa [a] using coeff_sum_C_X d

private theorem zero_c_sums : HasAffineBCH 0 c c := by
  apply affine_from_column
  · exact delta_zero_c_sq
  · rw [degreeTerm_first, delta_zero_c]
    simpa [c] using coeff_sum_C_X 1
  · rw [degreeTerm_first, delta_zero_c]
    simpa [c] using coeff_sum_C_X d

end

end OMA.S_mo_427087

open OMA.S_mo_427087

/-- The inner sums vanish in the affine factor. The nonzero abelian coordinate
keeps all three inputs and both intermediate sums nonzero in the ambient algebra. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427087.main) := by
  intro h
  let v : Abelian := BoundedContinuousFunction.const ℕ 1
  have hEq := h (a, v) (b, v) (c, v) (0, v + v) (0, v + v)
    (c, (v + v) + v) (a, v + (v + v))
    ⟨ab_sums, rfl⟩ ⟨bc_sums, rfl⟩ ⟨zero_c_sums, rfl⟩ ⟨a_zero_sums, rfl⟩
  have h10 := congrArg (fun x : Banach => x.1.1) hEq
  norm_num [a, c] at h10
