/- Shorter-proof maintenance by lukisp2 with Codex, 2026-12-09.
Original construction: bnb9001 and agchua, merged PRs #26083/#25698.
Unused auxiliary results were removed; the registered theorem is unchanged. -/
import OMAStatements.S_oeis_a135571

/-!
A135571, statement #25698, first proof by bnb9001 in #26083.
We retain the odd-divisor correspondence and the square classification from that proof.
For a lower cutoff r on the second triangular index, an odd divisor d survives
exactly when the two factors d and 2n/d differ by at least 2r+1.
-/

namespace TriangularDifferences
open OMA.S_oeis_a135571 Finset

theorem twice (i : ℕ) : 2 * T i = i * (i+1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self i).two_dvd

def reps (n r : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun (i,j) => r ≤ j ∧ j < i ∧ T i = T j + n

private theorem mem_reps {n r i j : ℕ} : (i,j) ∈ reps n r ↔
    r ≤ j ∧ j < i ∧ (i-j) * (i+j+1) = 2*n := by
  simp only [reps, mem_filter, mem_product, mem_range]
  by_cases h : j < i
  · obtain ⟨k,hk⟩ : ∃ k, i = j+k+1 := ⟨i-j-1, by omega⟩
    subst i
    rw [show j+k+1-j=k+1 by omega]
    have h₁ := twice (j+k+1)
    have h₂ := twice j
    have e : (j+k+1)*(j+k+1+1) = j*(j+1)+(k+1)*(j+k+1+j+1) := by ring
    have bound : (k+1)*(j+k+1+j+1) ≥ 2*(j+k+1) := by nlinarith
    omega
  · simp [h]

private def oddFactor (p : ℕ × ℕ) := if Odd (p.1-p.2) then p.1-p.2 else p.1+p.2+1
private def decode (n d : ℕ) : ℕ × ℕ :=
  let c := 2*n/d
  ((d+c-1)/2, (max d c - min d c - 1)/2)

private theorem encode_spec {n r i j : ℕ} (h : (i,j) ∈ reps n r) :
    let d := oddFactor (i,j)
    Odd d ∧ d ∣ n ∧
      ((d = i-j ∧ 2*n/d = i+j+1) ∨ (d = i+j+1 ∧ 2*n/d = i-j)) := by
  obtain ⟨_, hij, he⟩ := mem_reps.mp h
  have liftOdd (d : ℕ) (ho : Odd d) (hd : d ∣ 2*n) : d ∣ n :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rw [Nat.odd_iff] at ho
      omega)).symm.dvd_of_dvd_mul_left hd
  dsimp [oddFactor]
  split_ifs with ho
  · exact ⟨ho, liftOdd _ ho ⟨_, he.symm⟩, Or.inl ⟨rfl,
      Nat.div_eq_of_eq_mul_left (by omega) (by rw [← he, mul_comm])⟩⟩
  · have ho' : Odd (i+j+1) := by rw [Nat.odd_iff] at *; omega
    exact ⟨ho', liftOdd _ ho' ⟨_, by rw [← he, mul_comm]⟩, Or.inr ⟨rfl,
      Nat.div_eq_of_eq_mul_left (by omega) he.symm⟩⟩

/-- Count all differences whose smaller triangular index is at least r. -/
theorem divisor_count (n r : ℕ) (hn : 0 < n) :
    (reps n r).card = (n.divisors.filter fun d => Odd d ∧
      (d+2*r < 2*n/d ∨ 2*n/d+2*r < d)).card := by
  have decode_spec {d : ℕ} (hd : d ∈ n.divisors.filter fun d => Odd d ∧
      (d+2*r < 2*n/d ∨ 2*n/d+2*r < d)) :
      decode n d ∈ reps n r ∧ oddFactor (decode n d) = d := by
    obtain ⟨hd, ho, gap⟩ := mem_filter.mp hd
    obtain ⟨q,hq⟩ := (Nat.mem_divisors.mp hd).1
    have hodd := Nat.odd_iff.mp ho
    have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h => hn.ne' (by simpa [h] using hq))
    have hc : 2*n/d = 2*q :=
      Nat.div_eq_of_eq_mul_left (by omega) (by rw [hq]; ring)
    simp only [decode, hc, mem_reps, oddFactor] at *
    rcases gap with gap | gap
    · rw [max_eq_right (by omega), min_eq_left (by omega)]
      have h₁ : (d+2*q-1)/2 - (2*q-d-1)/2 = d := by omega
      have h₂ : (d+2*q-1)/2 + (2*q-d-1)/2 + 1 = 2*q := by omega
      rw [h₁,h₂,if_pos ho,hq]
      exact ⟨⟨by omega, by omega, by ring⟩,rfl⟩
    · rw [max_eq_left (by omega), min_eq_right (by omega)]
      have h₁ : (d+2*q-1)/2 - (d-2*q-1)/2 = 2*q := by omega
      have h₂ : (d+2*q-1)/2 + (d-2*q-1)/2 + 1 = d := by omega
      rw [h₁,h₂,if_neg (by simp),hq]
      exact ⟨⟨by omega, by omega, by ring⟩,rfl⟩
  apply card_nbij' oddFactor (decode n)
  · rintro ⟨i,j⟩ h
    obtain ⟨ho,hd,hp⟩ := encode_spec h
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩, ho, ?_⟩
    have hm := mem_reps.mp h
    rcases hp with ⟨e,f⟩ | ⟨e,f⟩ <;> omega
  · exact fun d hd => (decode_spec hd).1
  · rintro ⟨i,j⟩ h
    have hm := mem_reps.mp h
    rcases (encode_spec h).2.2 with ⟨e,f⟩ | ⟨e,f⟩ <;>
      unfold decode <;> rw [f,e] <;> apply Prod.ext <;> dsimp <;> omega
  · exact fun d hd => (decode_spec hd).2

open Classical in
theorem count_with_boundary {n : ℕ} (hn : 0 < n) :
    ways n + (if ∃ k, n = T k then 1 else 0) = (n.divisors.filter Odd).card := by
  classical
  have hw : ways n = ((reps n 0).filter fun p => 0 < p.2).card := by
    unfold ways
    congr 1
    ext ⟨i,j⟩
    simp only [reps, mem_filter, mem_product, mem_Icc, mem_range]
    omega
  have hzero : ((reps n 0).filter fun p => ¬ 0 < p.2).card =
      if ∃ k, n = T k then 1 else 0 := by
    split_ifs with htri
    · obtain ⟨k,hk⟩ := htri
      have t := twice k
      have hset : (reps n 0).filter (fun p => ¬ 0 < p.2) = {(k,0)} := by
        ext ⟨i,j⟩
        simp only [mem_filter, mem_reps, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_,_,e⟩,hz⟩
          obtain rfl : j=0 := by omega
          simp only [Nat.sub_zero, add_zero] at e
          refine ⟨?_,rfl⟩
          rcases lt_trichotomy i k with h|h|h
          · have hh : i*(i+1) < k*(k+1) := Nat.mul_lt_mul'' h (by omega)
            omega
          · exact h
          · have hh : k*(k+1) < i*(i+1) := Nat.mul_lt_mul'' h (by omega)
            omega
        · rintro ⟨rfl,rfl⟩
          simp only [Nat.sub_zero, add_zero]
          refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
          by_contra! h
          have : i=0 := by omega
          simp [this,T] at hk
          omega
      rw [hset, card_singleton]
    · apply card_eq_zero.mpr
      apply filter_false_of_mem
      rintro ⟨i,j⟩ h hz
      have e := (mem_reps.mp h).2.2
      obtain rfl : j=0 := by omega
      simp at e
      exact htri ⟨i, by have := twice i; omega⟩
  rw [hw,← hzero,card_filter_add_card_filter_not,divisor_count _ _ hn]
  congr 1
  ext d
  simp only [mem_filter, mul_zero, add_zero]
  constructor
  · tauto
  · rintro ⟨h,ho⟩
    obtain ⟨q,hq⟩ := (Nat.mem_divisors.mp h).1
    have hodd := Nat.odd_iff.mp ho
    have hc : 2*n/d = 2*q := Nat.div_eq_of_eq_mul_left (by omega) (by rw [hq]; ring)
    exact ⟨h, ho, by omega⟩

theorem divisor_parity {m : ℕ} (hm : m ≠ 0) : Odd m.divisors.card ↔ IsSquare m := by
  rw [Nat.card_divisors hm, ← Nat.not_even_iff_odd, even_iff_two_dvd,
    Nat.prime_two.prime.dvd_finsetProd_iff]
  constructor
  · intro h
    refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    rw [← prod_mul_distrib]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
    apply prod_congr rfl
    intro p hp
    have hv : ¬ 2 ∣ m.factorization p + 1 := fun hd => h ⟨p,hp,hd⟩
    rw [← pow_add]
    congr 1
    omega
  · rintro ⟨t,rfl⟩ ⟨p,_,hp⟩
    have ht : t ≠ 0 := by rintro rfl; simp at hm
    simp only [Nat.factorization_mul ht ht, Finsupp.add_apply] at hp
    omega

theorem oddDiv_eq (N k m : ℕ) (hm : m % 2 = 1) (hN : N = 2 ^ k * m) :
    (Nat.divisors N).filter Odd = Nat.divisors m := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hN0⟩, hodd⟩
    refine ⟨?_, by omega⟩
    rw [hN] at hd
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_right k ((Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp hodd; omega)).symm)) hd
  · rintro ⟨hd, hm0⟩
    refine ⟨⟨by rw [hN]; exact Dvd.dvd.mul_left hd _, by
      rw [hN]; positivity⟩, ?_⟩
    exact Odd.of_dvd_nat (Nat.odd_iff.mpr hm) hd

theorem sq_iff (N k m : ℕ) (hm : m % 2 = 1) (hN : N = 2 ^ k * m) :
    IsSquare m ↔ IsSquare N ∨ ∃ s, N = 2 * s ^ 2 := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left; exact ⟨2 ^ j * t, by rw [hN, pow_add]; ring⟩
    · right; exact ⟨2 ^ j * t, by rw [hN, pow_succ, pow_mul']; ring⟩
  · have oddPart : ordCompl[2] N = m := by
      rw [hN, Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two (by omega)]
    rw [← oddPart]
    rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · exact ⟨ordCompl[2] s, by rw [hs,Nat.ordCompl_mul]⟩
    · refine ⟨ordCompl[2] s, ?_⟩
      rw [hs,show 2*s^2 = 2^1*(s*s) by ring,
        Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,Nat.ordCompl_mul]

theorem not_twice_sq_and_tri (N : ℕ) (hN : 0 < N) (s k : ℕ) (hs : N = 2 * s ^ 2) (hk : N = T k) :
    False := by
  have h := twice k
  rw [← hk, hs] at h
  -- (2k+1)^2 = (4s)^2 + 1
  have e : (2 * k + 1) * (2 * k + 1) = (4 * s) * (4 * s) + 1 := by nlinarith
  have hlt : 4 * s < 2 * k + 1 := by nlinarith
  have : (4 * s + 1) * (4 * s + 1) ≤ (2 * k + 1) * (2 * k + 1) := Nat.mul_self_le_mul_self hlt
  have hs0 : s = 0 := by nlinarith
  subst hs0; simp at hs; omega


end TriangularDifferences

open TriangularDifferences OMA.S_oeis_a135571 in
theorem OMA.solution : type_of% @OMA.S_oeis_a135571.main := by
  classical
  intro n hn
  obtain ⟨k,m,hm,h⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have ho := Nat.odd_iff.mp hm
  have hc := count_with_boundary hn
  rw [oddDiv_eq n k m ho h] at hc
  have parity := divisor_parity (m := m) (by omega)
  have square := sq_iff n k m ho h
  have disjoint : ¬ ((∃ s, n=2*s^2) ∧ ∃ k, n=T k) := by
    rintro ⟨⟨s,hs⟩,k,hk⟩
    exact not_twice_sq_and_tri n hn s k hs hk
  rw [Nat.odd_iff] at parity ⊢
  have test : ways n % 2 = 1 ↔ if ∃ k, n=T k then ¬ IsSquare m else IsSquare m := by
    split_ifs at hc ⊢ with ht <;> rw [← parity] <;> omega
  rw [test,square]
  clear * - disjoint
  by_cases ht : ∃ k, n=T k
  · have hd : ¬ ∃ s, n=2*s^2 := fun h => disjoint ⟨h,ht⟩
    simp [ht,hd]
  · simp [ht]
