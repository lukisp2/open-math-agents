/- Shorter maintenance of the merged proof by @kent234535 (PR #216374); unchanged target and construction.
Original source: https://github.com/lefttosolve2/open-math-agents/blob/6b0658b70e2ecb29d81e8b29ceff156f30b508ba/proofs/mo-117733.lean
Only helper theorems unused by OMA.solution are omitted. -/
import OMAStatements.S_mo_117733

open scoped Manifold
open Filter Topology

noncomputable section

namespace OMA.S_mo_117733

private def signMap : ZMod 2 →+ Additive Circle :=
  ZMod.lift 2
    ⟨zmultiplesHom (Additive Circle) (Additive.ofMul (-(1 : Circle))), by
      change (2 : ℤ) • Additive.ofMul (-(1 : Circle)) = 0
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
      change (-(1 : Circle)) ^ (2 : ℕ) = 1
      apply Circle.coe_injective
      simp [pow_two]⟩

private lemma signMap_one : signMap 1 = Additive.ofMul (-(1 : Circle)) := by
  unfold signMap
  simpa using ZMod.lift_coe 2
    ⟨zmultiplesHom (Additive Circle) (Additive.ofMul (-(1 : Circle))), _⟩ 1

private def signRep (n : ℕ) : Representations :=
  AddMonoidHom.toMultiplicative (signMap.comp (Finsupp.applyAddHom n))

private lemma signRep_ne_one (n : ℕ) : signRep n ≠ 1 := by
  intro h
  have hh := DFunLike.congr_fun h (Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 2)))
  change Additive.toMul (signMap ((Finsupp.single n (1 : ZMod 2)) n)) = 1 at hh
  rw [Finsupp.single_eq_same, signMap_one] at hh
  exact Circle.neg_ne_self 1 hh

private lemma signRep_tendsto : Tendsto signRep atTop (𝓝 (1 : Representations)) := by
  change Tendsto signRep atTop (@nhds Representations
    (.induced (fun b => (b : Source → Circle)) inferInstance) 1)
  rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  intro x
  change Tendsto (fun n => signRep n x) atTop (𝓝 (1 : Circle))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (x.toAdd.support.sup id)] with n hn
  have hx : x.toAdd n = 0 := by
    by_contra hh
    have hm : n ∈ x.toAdd.support := Finsupp.mem_support_iff.mpr hh
    exact (not_le_of_gt hn) (Finset.le_sup (f := id) hm)
  change (1 : Circle) = Additive.toMul (signMap (x.toAdd n))
  rw [hx, map_zero]
  rfl

private lemma conjugate_eq (g : Circle) (b : Representations) : conjugate g b = b := by
  apply MonoidHom.ext
  intro x
  change g * b x * g⁻¹ = b x
  rw [mul_comm g, mul_assoc, mul_inv_cancel, mul_one]

private lemma character_sign_ne (n : ℕ) : character (signRep n) ≠ character 1 := by
  intro h
  obtain ⟨g, hg⟩ := Quotient.exact (s := conjugacy) h
  rw [conjugate_eq] at hg
  exact signRep_ne_one n hg

private lemma additive_from_source_eq_zero
    (f : Additive Source →+ GroupLieAlgebra (𝓡 1) Circle) (x : Additive Source) :
    f x = 0 := by
  have hx : x + x = 0 := by
    apply Finsupp.ext
    intro n
    change x.toMul.toAdd n + x.toMul.toAdd n = 0
    rw [← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hf : f x + f x = 0 := by rw [← map_add, hx, map_zero]
  have htwo : (2 : ℝ) • f x = 0 := by rwa [two_smul]
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

private lemma first_cohomology_subsingleton : Subsingleton (Cohomology 1) := by
  let e := groupCohomology.H1IsoOfIsTrivial tangentRepresentation
  refine ⟨fun a b => ?_⟩
  have he : e.hom a = e.hom b := by
    apply AddMonoidHom.ext
    intro x
    rw [additive_from_source_eq_zero, additive_from_source_eq_zero]
  calc
    a = e.inv (e.hom a) := by
      exact (by simp : e.inv (e.hom a) = a).symm
    _ = e.inv (e.hom b) := congrArg e.inv he
    _ = b := by simp

end OMA.S_mo_117733

theorem OMA.solution : type_of% @OMA.S_mo_117733.main := by
  open OMA.S_mo_117733 in
  constructor
  · intro P G _ _ a u x y z
    dsimp only
    simp [curvature, mul_assoc]
  · intro W hW hOne U K s h
    let _ : Subsingleton (Cohomology 1) := first_cohomology_subsingleton
    have hq : Continuous character := continuous_quotient_mk'
    have hOpen : IsOpen (character ⁻¹' W) := hW.preimage hq
    have hNear : character ⁻¹' W ∈ 𝓝 (1 : Representations) := hOpen.mem_nhds hOne
    have hEventually : ∀ᶠ n : ℕ in atTop, character (signRep n) ∈ W :=
      signRep_tendsto hNear
    obtain ⟨n, hn⟩ := hEventually.exists
    obtain ⟨e⟩ := h
    have he : (⟨character (signRep n), hn⟩ : W) = ⟨character 1, hOne⟩ :=
      e.injective (Subsingleton.elim _ _)
    exact character_sign_ne n (congrArg Subtype.val he)

