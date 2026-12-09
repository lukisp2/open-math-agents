import OMAStatements.S_mo_264014

-- Source: the merged proof at
-- https://github.com/lefttosolve2/open-math-agents/blob/2833412018b05ee918168e6fb62de938663c18a3/proofs/mo-264014.lean
-- The construction is unchanged; unused private orbit-closure lemmas are removed.

/- Crux. Existence of a vector with the prescribed scheme-theoretic stabilizer.

For every G H : ComplexSchemes with [GrpObj G] and [GrpObj H] and every
i : H ⟶ G with [IsMonHom i] and [IsClosedImmersion i.left], assume that
G and H satisfy IsAffineVariety, G.left is connected, and
(ComplexPoint ⟶ G) is solvable. There exist V : ComplexSchemes satisfying
IsAffineVariety, a : G ⊗ V ⟶ V, and v : ComplexPoint ⟶ V such that
for every T : ComplexSchemes and x : T ⟶ V,
lift (1 : T ⟶ G) x ≫ a = x, and for every T : ComplexSchemes,
g h : T ⟶ G, and x : T ⟶ V,
lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a.
For f := lift (𝟙 G) (toUnit G ≫ v) ≫ a, the square
IsPullback i (toUnit H) f (MonObj.one ≫ f) holds.

Take a finite-dimensional space of translates containing generators of the
ideal of H. Inside that space, the functions vanishing on H determine a line
in the exterior power. Extend the character of this line by Lie–Kolchin and
twist to fix its generator. The determinant identities over the section ring
of each test scheme give the vanishing of the ideal generators.
-/

open Set
open scoped Pointwise

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory MonObj

private theorem orbit_pullback_of_stabilizer
    {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G H Q : C} [GrpObj G] (i : H ⟶ G) (q : G ⟶ Q) (action : G ⊗ Q ⟶ Q)
    (hequiv : ∀ {X : C} (a b : X ⟶ G),
      (a * b) ≫ q = lift a (b ≫ q) ≫ action)
    (hfiber : IsPullback i (toUnit H) q (MonObj.one ≫ q)) :
    IsPullback (fst G H) ((𝟙 G ⊗ₘ i) ≫ MonObj.mul) q q := by
  have hright : (𝟙 G ⊗ₘ i) ≫ MonObj.mul =
      fst G H * (snd G H ≫ i) := by
    rw [Hom.mul_def, ← lift_fst_comp_snd_comp (𝟙 G) i, Category.comp_id]
  have hbase {X : C} (b : X ⟶ H) : (b ≫ i) ≫ q = (1 : X ⟶ G) ≫ q := by
    simp [Category.assoc, hfiber.w, Hom.one_def]
  have hcomm : fst G H ≫ q = ((𝟙 G ⊗ₘ i) ≫ MonObj.mul) ≫ q := by
    rw [hright, hequiv, hbase, ← hequiv, mul_one]
  have hdiv {X : C} (a b : X ⟶ G) (hab : a ≫ q = b ≫ q) :
      (a⁻¹ * b) ≫ q = (1 : X ⟶ G) ≫ q := by
    rw [hequiv, ← hab, ← hequiv, inv_mul_cancel]
  let factor (s : PullbackCone q q) : s.pt ⟶ H :=
    hfiber.lift (s.fst⁻¹ * s.snd) (toUnit _) (by
      simpa [Hom.one_def, Category.assoc] using hdiv s.fst s.snd s.condition)
  have hfactor (s : PullbackCone q q) : factor s ≫ i = s.fst⁻¹ * s.snd := by
    simp [factor]
  refine IsPullback.of_isLimit' ⟨hcomm⟩
    (PullbackCone.IsLimit.mk hcomm (fun s ↦ lift s.fst (factor s)) ?_ ?_ ?_)
  · intro s
    simp
  · intro s
    rw [hright, MonObj.comp_mul]
    simp [hfactor]
  · intro s m hl hr
    apply CartesianMonoidalCategory.hom_ext
    · simpa using hl
    · simp only [lift_snd]
      apply hfiber.hom_ext
      · rw [hfactor]
        simp only [hright, MonObj.comp_mul, hl, Category.assoc] at hr
        rw [← hr, ← mul_assoc, inv_mul_cancel, one_mul]
        exact Category.assoc _ _ _
      · exact isTerminalTensorUnit.hom_ext _ _

private def pullbackRepresentation (k Γ X : Type*) [Field k] [Group Γ] [MulAction Γ X] :
    Representation k Γ (X → k) where
  toFun g :=
    { toFun := fun f x ↦ f (g⁻¹ • x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

private def orbitClosure {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (x : X) : SubMulAction Γ X where
  carrier := closure (MulAction.orbit Γ x)
  smul_mem' g y hy := by
    have hc := image_closure_subset_closure_image (continuous_const_smul (T := X) g)
      (s := MulAction.orbit Γ x)
    exact closure_mono (MulAction.mapsTo_smul_orbit g x).image_subset (hc ⟨y, hy, rfl⟩)

open AlgebraicGeometry OMA.S_mo_264014

private theorem closed_subgroup_isAffineVariety
    {G H : ComplexSchemes} (i : H ⟶ G) (hG : IsAffineVariety G)
    (hH : IsReduced H.left) (hi : IsClosedImmersion i.left) : IsAffineVariety H := by
  letI : IsAffine G.left := hG.1
  letI : LocallyOfFiniteType G.hom := hG.2.2
  have hcomp : LocallyOfFiniteType (i.left ≫ G.hom) := inferInstance
  exact ⟨isAffine_of_isAffineHom i.left, hH, i.w ▸ hcomp⟩

private theorem finite_type_between_complex_varieties
    {X Y : ComplexSchemes} (q : X ⟶ Y)
    (hX : IsAffineVariety X) (hY : IsAffineVariety Y) :
    LocallyOfFinitePresentation q.left := by
  letI : LocallyOfFiniteType X.hom := hX.2.2
  letI : LocallyOfFiniteType Y.hom := hY.2.2
  letI : LocallyOfFiniteType (q.left ≫ Y.hom) := q.w.symm ▸ hX.2.2
  letI : LocallyOfFiniteType q.left := locallyOfFiniteType_of_comp q.left Y.hom
  haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  infer_instance

private theorem genericPoint_mem_smoothLocus_of_integral
    {X Y : ComplexSchemes} (q : X ⟶ Y)
    [IsIntegral X.left] [IsIntegral Y.left] [LocallyOfFinitePresentation q.left]
    (hq : DenseRange q.left) :
    genericPoint X.left ∈ q.left.smoothLocus := by
  have hgen : q.left (genericPoint X.left) = genericPoint Y.left := by
    apply ((genericPoint_spec Y.left).eq _).symm
    convert (genericPoint_spec X.left).image q.left.continuous using 1
    simpa only [image_univ] using (denseRange_iff_closure_range.mp hq).symm
  have h := LocallyOfFiniteType.stalkMap q.left (genericPoint X.left)
  rw [Scheme.Hom.mem_smoothLocus]
  have hfield : IsField (Y.left.presheaf.stalk (q.left (genericPoint X.left))) := by
    rw [hgen]
    exact Field.toIsField Y.left.functionField
  letI : Field (Y.left.presheaf.stalk (q.left (genericPoint X.left))) := hfield.toField
  let base : ℂ →+* Y.left.presheaf.stalk (q.left (genericPoint X.left)) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤
        (Y.hom (q.left (genericPoint X.left))) (mem_univ _) ≫
      Y.hom.stalkMap (q.left (genericPoint X.left))).hom
  letI : CharZero (Y.left.presheaf.stalk (q.left (genericPoint X.left))) :=
    charZero_of_injective_ringHom base.injective
  algebraize [(q.left.stalkMap (genericPoint X.left)).hom]
  exact Algebra.FormallySmooth.of_perfectField

private noncomputable def actionTranslation {C : Type*} [Category C]
    [CartesianMonoidalCategory C] {G X : C} [GrpObj G] (a : G ⊗ X ⟶ X)
    (hu : ∀ {T : C} (x : T ⟶ X), lift (1 : T ⟶ G) x ≫ a = x)
    (hm : ∀ {T : C} (g h : T ⟶ G) (x : T ⟶ X),
      lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a)
    (g : 𝟙_ C ⟶ G) : X ≅ X where
  hom := lift (toUnit X ≫ g) (𝟙 X) ≫ a
  inv := lift (toUnit X ≫ g⁻¹) (𝟙 X) ≫ a
  hom_inv_id := by simp only [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id,
    ← hm, ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one, hu]
  inv_hom_id := by simp only [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id,
    ← hm, ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, hu]

private theorem smooth_of_translations
    {G Q : ComplexSchemes} (q : G ⟶ Q)
    [LocallyOfFiniteType G.hom] [LocallyOfFinitePresentation q.left]
    (hgen : (q.left.smoothLocus : Set G.left).Nonempty)
    (htrans : ∀ x y : ComplexPoint ⟶ G, ∃ (α : G ≅ G) (β : Q ≅ Q),
      x ≫ α.hom = y ∧ α.hom ≫ q = q ≫ β.hom) : Smooth q.left := by
  letI : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← nonempty_compl]
  intro hbad
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hbad
    q.left.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hgen
    q.left.smoothLocus.2.isLocallyClosed
  let x' : ComplexPoint ⟶ G := Over.homMk _ (pointOfClosedPoint_comp G.hom x hxc)
  let y' : ComplexPoint ⟶ G := Over.homMk _ (pointOfClosedPoint_comp G.hom y hyc)
  obtain ⟨α, β, hα, hβ⟩ := htrans x' y'
  let α' : G.left ≅ G.left := (Over.forget _).mapIso α
  let β' : Q.left ≅ Q.left := (Over.forget _).mapIso β
  have hα' : α'.hom x = y := by
    have hh := congrArg (fun t : ComplexPoint ⟶ G ↦
      t.left (IsLocalRing.closedPoint ℂ)) hα
    change α'.hom (x'.left (IsLocalRing.closedPoint ℂ)) =
      y'.left (IsLocalRing.closedPoint ℂ) at hh
    have hpx : x'.left (IsLocalRing.closedPoint ℂ) = x := pointOfClosedPoint_apply _ _ _ _
    have hpy : y'.left (IsLocalRing.closedPoint ℂ) = y := pointOfClosedPoint_apply _ _ _ _
    rw [hpx, hpy] at hh
    exact hh
  have hβ' : α'.hom ≫ q.left = q.left ≫ β'.hom :=
    congrArg (fun t : G ⟶ Q ↦ t.left) hβ
  have hy' : x ∈ (α'.hom ≫ q.left).smoothLocus := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_preimage, hα']
    exact hy
  apply hx
  rw [Scheme.Hom.mem_smoothLocus, hβ', Scheme.Hom.stalkMap_comp] at hy'
  exact Scheme.Hom.mem_smoothLocus.mpr
    ((RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      (β'.hom.stalkMap (q.left x)) (q.left.stalkMap x)).mp hy')

private theorem irreducible_of_closed_point_homogeneity
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [JacobsonSpace X]
    (hf : (irreducibleComponents X).Finite)
    (htrans : ∀ x y : X, x ∈ closedPoints X → y ∈ closedPoints X →
      ∃ f : X → X, Topology.IsOpenEmbedding f ∧ Function.Surjective f ∧ f x = y) :
    IrreducibleSpace X := by
  classical
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  let Z := irreducibleComponent z
  have hZ : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents z
  let W := ⋃₀ (irreducibleComponents X \ {Z})
  have hWclosed : IsClosed W := by
    change IsClosed (⋃₀ (irreducibleComponents X \ {Z}))
    rw [sUnion_eq_biUnion]
    exact hf.sdiff.isClosed_biUnion fun C hC ↦ isClosed_of_mem_irreducibleComponents C hC.1
  have hnonempty : (Wᶜ).Nonempty := by
    rw [← closure_nonempty_iff, closure_sUnion_irreducibleComponents_sdiff_singleton hf Z hZ]
    exact hZ.1.1
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hnonempty
    hWclosed.isOpen_compl.isLocallyClosed
  have hunique (C : Set X) (hC : C ∈ irreducibleComponents X) (hxC : x ∈ C) : C = Z := by
    by_contra hne
    exact hx (mem_sUnion_of_mem hxC ⟨hC, hne⟩)
  have hdisj (C : Set X) (hC : C ∈ irreducibleComponents X) (hne : C ≠ Z) :
      Disjoint C Z := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hmeets
    obtain ⟨y, ⟨hyC, hyZ⟩, hyc⟩ := nonempty_inter_closedPoints hmeets
      ((isClosed_of_mem_irreducibleComponents C hC).inter
        (isClosed_of_mem_irreducibleComponents Z hZ)).isLocallyClosed
    obtain ⟨f, hf, hsurj, he⟩ := htrans x y hxc hyc
    have hpreC : f ⁻¹' C ∈ irreducibleComponents X :=
      preimage_mem_irreducibleComponents hC hf ⟨y, hyC, x, he⟩
    have hpreZ : f ⁻¹' Z ∈ irreducibleComponents X :=
      preimage_mem_irreducibleComponents hZ hf ⟨y, hyZ, x, he⟩
    have eqC := hunique _ hpreC (show f x ∈ C from he ▸ hyC)
    have eqZ := hunique _ hpreZ (show f x ∈ Z from he ▸ hyZ)
    exact hne (preimage_injective.mpr hsurj (eqC.trans eqZ.symm))
  have hZW : Z = Wᶜ := by
    apply Subset.antisymm
    · intro y hy hyW
      obtain ⟨C, ⟨hC, hne⟩, hyC⟩ := mem_sUnion.mp hyW
      exact disjoint_left.mp (hdisj C hC hne) hyC hy
    · intro y hy
      have hyun : y ∈ ⋃₀ irreducibleComponents X := by
        rw [sUnion_irreducibleComponents]
        exact mem_univ y
      obtain ⟨C, hC, hyC⟩ := mem_sUnion.mp hyun
      by_contra hyZ
      exact hy (mem_sUnion_of_mem hyC ⟨hC, fun h ↦ hyZ (h ▸ hyC)⟩)
  have hZopen : IsOpen Z := hZW.symm ▸ hWclosed.isOpen_compl
  have hZtop := (show IsClopen Z from ⟨isClosed_of_mem_irreducibleComponents Z hZ, hZopen⟩).eq_univ hZ.1.1
  apply (irreducibleSpace_def X).mpr
  change IsIrreducible (univ : Set X)
  rw [← hZtop]
  exact hZ.1

private theorem integral_of_connected_affine_group
    (G : ComplexSchemes) [GrpObj G] (hG : IsAffineVariety G)
    [ConnectedSpace G.left] : IsIntegral G.left := by
  letI : IsAffine G.left := hG.1
  letI : IsReduced G.left := hG.2.1
  letI : LocallyOfFiniteType G.hom := hG.2.2
  letI : IsNoetherian G.left := { __ := LocallyOfFiniteType.isLocallyNoetherian G.hom }
  letI : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  letI : IrreducibleSpace G.left := by
    apply irreducible_of_closed_point_homogeneity finite_irreducibleComponents_of_isNoetherian
    intro x y hx hy
    let x' : ComplexPoint ⟶ G := Over.homMk _ (pointOfClosedPoint_comp G.hom x hx)
    let y' : ComplexPoint ⟶ G := Over.homMk _ (pointOfClosedPoint_comp G.hom y hy)
    let g := y' * x'⁻¹
    let α := actionTranslation (MonObj.mul : G ⊗ G ⟶ G)
      (fun _ ↦ one_mul _) (fun _ _ _ ↦ mul_assoc ..) g
    have hα : x' ≫ α.hom = y' := by
      change x' ≫ lift (toUnit G ≫ g) (𝟙 G) ≫ MonObj.mul = y'
      rw [comp_lift_assoc, Category.comp_id]
      have hunit : x' ≫ toUnit G = 𝟙 ComplexPoint := isTerminalTensorUnit.hom_ext _ _
      rw [← Category.assoc, hunit, Category.id_comp]
      change (y' * x'⁻¹) * x' = y'
      simp
    let f := α.hom.left
    letI : IsIso f := (Over.forget _).map_isIso α.hom
    refine ⟨f, f.isOpenEmbedding, f.surjective, ?_⟩
    have hh := congrArg (fun t : ComplexPoint ⟶ G ↦
      t.left (IsLocalRing.closedPoint ℂ)) hα
    change f (x'.left (IsLocalRing.closedPoint ℂ)) = y'.left (IsLocalRing.closedPoint ℂ) at hh
    have hpx : x'.left (IsLocalRing.closedPoint ℂ) = x := pointOfClosedPoint_apply _ _ _ _
    have hpy : y'.left (IsLocalRing.closedPoint ℂ) = y := pointOfClosedPoint_apply _ _ _ _
    rwa [hpx, hpy] at hh
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem lift_through_closed_immersion
    {X Y Z : ComplexSchemes} (f : X ⟶ Z) (j : Y ⟶ Z)
    [IsReduced X.left] [IsClosedImmersion j.left]
    (hr : range f.left ⊆ range j.left) : ∃ g : X ⟶ Y, g ≫ j = f := by
  let p := pullback.fst f.left j.left
  letI : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst f.left j.left))
  letI : Surjective p := by
    refine ⟨?_⟩
    change Function.Surjective (pullback.fst f.left j.left : _ → _)
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact eq_univ_of_forall fun x ↦ hr (mem_range_self x)
  letI : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  let g := inv p ≫ pullback.snd f.left j.left
  have hg : g ≫ j.left = f.left := by
    dsimp [g]
    rw [Category.assoc, ← pullback.condition]
    simp [p]
  refine ⟨Over.homMk g ?_, ?_⟩
  · rw [← j.w, ← Category.assoc, hg, f.w]
  · exact Over.OverMorphism.ext hg

private theorem affine_scheme_image
    {X Y : ComplexSchemes} (f : X ⟶ Y) (hX : IsAffineVariety X) (hY : IsAffineVariety Y) :
    ∃ (I : ComplexSchemes) (q : X ⟶ I) (j : I ⟶ Y),
      IsAffineVariety I ∧ IsClosedImmersion j.left ∧ q ≫ j = f ∧ DenseRange q.left := by
  letI : IsAffine X.left := hX.1
  letI : IsAffine Y.left := hY.1
  letI : IsReduced X.left := hX.2.1
  letI : LocallyOfFiniteType Y.hom := hY.2.2
  letI : QuasiCompact f.left := inferInstance
  let I : ComplexSchemes := Over.mk (f.left.imageι ≫ Y.hom)
  let q : X ⟶ I := Over.homMk f.left.toImage (by
    change f.left.toImage ≫ f.left.imageι ≫ Y.hom = X.hom
    rw [← Category.assoc, f.left.toImage_imageι, f.w])
  let j : I ⟶ Y := Over.homMk f.left.imageι
  haveI : IsAffine f.left.image := isAffine_of_isAffineHom f.left.imageι
  have hinj : Function.Injective f.left.toImage.appTop := by
    have he := f.left.toImage_app_injective ⟨⊤, isAffineOpen_top Y.left⟩
    rw [Scheme.Hom.preimage_top] at he
    exact he
  haveI : _root_.IsReduced Γ(f.left.image, ⊤) :=
    isReduced_of_injective f.left.toImage.appTop.hom hinj
  have hred := isReduced_of_isAffine_isReduced (X := f.left.image)
  refine ⟨I, q, j, ⟨inferInstanceAs (IsAffine f.left.image), hred, ?_⟩,
    inferInstanceAs (IsClosedImmersion f.left.imageι), ?_, ?_⟩
  · exact inferInstanceAs (LocallyOfFiniteType (f.left.imageι ≫ Y.hom))
  · exact Over.OverMorphism.ext f.left.toImage_imageι
  · exact IsDominant.denseRange (f := f.left.toImage)

private theorem restrict_image_translation
    {G Q V : ComplexSchemes} (q : G ⟶ Q) (j : Q ⟶ V)
    [IsClosedImmersion j.left] [IsReduced Q.left]
    (hq : DenseRange q.left) (α : G ≅ G) (β : V ≅ V)
    (he : α.hom ≫ q ≫ j = q ≫ j ≫ β.hom) :
    ∃ eQ : Q ≅ Q, α.hom ≫ q = q ≫ eQ.hom ∧ eQ.hom ≫ j = j ≫ β.hom := by
  letI : Mono j := (Over.forget _).mono_of_mono_map (f := j)
    (inferInstanceAs (Mono j.left))
  have liftIso (u : G ≅ G) (v : V ≅ V)
      (hv : u.hom ≫ q ≫ j = q ≫ j ≫ v.hom) :
      ∃ w : Q ⟶ Q, w ≫ j = j ≫ v.hom := by
    apply lift_through_closed_immersion
    have hc : IsClosed ((j ≫ v.hom).left ⁻¹' range j.left) :=
      j.left.isClosedEmbedding.isClosed_range.preimage (j ≫ v.hom).left.continuous
    have hs : range q.left ⊆ (j ≫ v.hom).left ⁻¹' range j.left := by
      rintro _ ⟨x, rfl⟩
      have hx := congrArg (fun t : G ⟶ V ↦ t.left x) hv
      change j.left (q.left (u.hom.left x)) = (j ≫ v.hom).left (q.left x) at hx
      exact ⟨q.left (u.hom.left x), hx⟩
    have hall := closure_minimal hs hc
    rw [hq.closure_range] at hall
    rintro _ ⟨x, rfl⟩
    exact hall (mem_univ x)
  obtain ⟨w, hw⟩ := liftIso α β he
  have he' : α.inv ≫ q ≫ j = q ≫ j ≫ β.inv := by
    rw [← cancel_mono β.hom]
    simp only [Category.assoc, β.inv_hom_id, Category.comp_id, ← he, Iso.inv_hom_id_assoc]
  obtain ⟨w', hw'⟩ := liftIso α.symm β.symm he'
  change w' ≫ j = j ≫ β.inv at hw'
  let eQ : Q ≅ Q := ⟨w, w', by
    rw [← cancel_mono j, Category.assoc, hw', ← Category.assoc, hw]
    simp, by
    rw [← cancel_mono j, Category.assoc, hw, ← Category.assoc, hw']
    simp⟩
  refine ⟨eQ, ?_, hw⟩
  rw [← cancel_mono j, Category.assoc, Category.assoc]
  exact he.trans (by change q ≫ j ≫ β.hom = q ≫ w ≫ j; rw [hw])

private theorem smooth_of_affine_orbit_factor
    {G Q V : ComplexSchemes} [GrpObj G] [ConnectedSpace G.left]
    (hG : IsAffineVariety G) (hQ : IsAffineVariety Q)
    (f : G ⟶ V) (q : G ⟶ Q) (j : Q ⟶ V) (a : G ⊗ V ⟶ V)
    (hj : IsClosedImmersion j.left) (hfac : q ≫ j = f) (hdense : DenseRange q.left)
    (hu : ∀ {T : ComplexSchemes} (x : T ⟶ V), lift (1 : T ⟶ G) x ≫ a = x)
    (hm : ∀ {T : ComplexSchemes} (g h : T ⟶ G) (x : T ⟶ V),
      lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a)
    (hequiv : ∀ {T : ComplexSchemes} (g h : T ⟶ G),
      (g * h) ≫ f = lift g (h ≫ f) ≫ a) : Smooth q.left := by
  letI : IsClosedImmersion j.left := hj
  letI : IsReduced Q.left := hQ.2.1
  letI : IsIntegral G.left := integral_of_connected_affine_group G hG
  letI : LocallyOfFiniteType G.hom := hG.2.2
  letI : LocallyOfFinitePresentation q.left := finite_type_between_complex_varieties q hG hQ
  letI : IrreducibleSpace Q.left := by
    apply (irreducibleSpace_def Q.left).mpr
    have hir := ((IrreducibleSpace.isIrreducible_univ G.left).image
      q.left q.left.continuous.continuousOn).closure
    rw [image_univ, hdense.closure_range] at hir
    exact hir
  letI : IsIntegral Q.left := isIntegral_of_irreducibleSpace_of_isReduced _
  apply smooth_of_translations q ⟨genericPoint G.left,
    genericPoint_mem_smoothLocus_of_integral q hdense⟩
  intro x y
  let g := y * x⁻¹
  let α := actionTranslation (MonObj.mul : G ⊗ G ⟶ G)
    (fun _ ↦ one_mul _) (fun _ _ _ ↦ mul_assoc ..) g
  let β := actionTranslation a hu hm g
  have hx : x ≫ α.hom = y := by
    change x ≫ lift (toUnit G ≫ g) (𝟙 G) ≫ MonObj.mul = y
    rw [comp_lift_assoc, Category.comp_id]
    have hunit : x ≫ toUnit G = 𝟙 ComplexPoint := isTerminalTensorUnit.hom_ext _ _
    rw [← Category.assoc, hunit, Category.id_comp]
    change (y * x⁻¹) * x = y
    simp
  have he : α.hom ≫ f = f ≫ β.hom := by
    change (lift (toUnit G ≫ g) (𝟙 G) ≫ MonObj.mul) ≫ f =
      f ≫ lift (toUnit V ≫ g) (𝟙 V) ≫ a
    rw [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id]
    exact hequiv (toUnit G ≫ g) (𝟙 G)
  obtain ⟨eQ, heQ, _⟩ := restrict_image_translation q j hdense α β (by rw [hfac, ← Category.assoc, hfac, he])
  exact ⟨α, eQ, hx, heQ⟩

private theorem point_in_range_iff
    {G V : ComplexSchemes} (hG : IsAffineVariety G) (hV : IsAffineVariety V)
    (f : G ⟶ V) (p : ComplexPoint ⟶ V) :
    p.left (IsLocalRing.closedPoint ℂ) ∈ range f.left ↔
      ∃ g : ComplexPoint ⟶ G, g ≫ f = p := by
  letI : LocallyOfFiniteType G.hom := hG.2.2
  letI : LocallyOfFiniteType V.hom := hV.2.2
  letI : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  constructor
  · rintro ⟨x, hx⟩
    have hw : p.left ≫ V.hom = 𝟙 _ := p.w
    let y := p.left (IsLocalRing.closedPoint ℂ)
    have hy : IsClosed ({y} : Set V.left) :=
      ((pointEquivClosedPoint V.hom) ⟨p.left, hw⟩).property
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
      (Z := f.left ⁻¹' {y}) ⟨x, hx⟩ (hy.preimage f.left.continuous).isLocallyClosed
    let g : ComplexPoint ⟶ G := Over.homMk _ (pointOfClosedPoint_comp G.hom z hzc)
    refine ⟨g, Over.OverMorphism.ext ?_⟩
    apply ext_of_apply_closedPoint_eq V.hom (g ≫ f).w hw
    change f.left (g.left (IsLocalRing.closedPoint ℂ)) = y
    have hgz : g.left (IsLocalRing.closedPoint ℂ) = z := pointOfClosedPoint_apply _ _ _ _
    rw [hgz]
    exact hz
  · rintro ⟨g, rfl⟩
    exact ⟨g.left (IsLocalRing.closedPoint ℂ), rfl⟩

private noncomputable def binomialPolynomial (k : Type*) [Field k] (j : ℕ) : Polynomial k :=
  Polynomial.C ((j.factorial : k)⁻¹) * descPochhammer k j

private def MatrixBand {n : ℕ} {R : Type*} [Zero R] (d : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j.val < i.val + d → M i j = 0

open scoped commutatorElement

private noncomputable def complexClosedPointEquiv (X : ComplexSchemes)
    [LocallyOfFiniteType X.hom] : (ComplexPoint ⟶ X) ≃ closedPoints X.left where
  toFun p := pointEquivClosedPoint X.hom ⟨p.left, p.w⟩
  invFun x := Over.homMk _ ((pointEquivClosedPoint X.hom).symm x).property
  left_inv p := by
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val ((pointEquivClosedPoint X.hom).symm_apply_apply ⟨p.left, p.w⟩)
  right_inv x := (pointEquivClosedPoint X.hom).apply_symm_apply x

private noncomputable def complexClosedPointAction
    {G X : ComplexSchemes} [GrpObj G] [LocallyOfFiniteType X.hom]
    (a : G ⊗ X ⟶ X)
    (hu : ∀ {T : ComplexSchemes} (x : T ⟶ X), lift (1 : T ⟶ G) x ≫ a = x)
    (hm : ∀ {T : ComplexSchemes} (g h : T ⟶ G) (x : T ⟶ X),
      lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a) :
    MulAction (ComplexPoint ⟶ G) (closedPoints X.left) where
  smul g x := complexClosedPointEquiv X (lift g ((complexClosedPointEquiv X).symm x) ≫ a)
  one_smul x := by
    change complexClosedPointEquiv X (lift 1 ((complexClosedPointEquiv X).symm x) ≫ a) = x
    rw [hu, Equiv.apply_symm_apply]
  mul_smul g h x := by
    let e := complexClosedPointEquiv X
    change e (lift (g * h) (e.symm x) ≫ a) =
      e (lift g (e.symm (e (lift h (e.symm x) ≫ a))) ≫ a)
    rw [hm, Equiv.symm_apply_apply]

private theorem preirreducible_image₂
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {s : Set X} {t : Set Y} (hs : IsPreirreducible s) (ht : IsPreirreducible t)
    (f : X → Y → Z) (hl : ∀ y, Continuous (fun x ↦ f x y))
    (hr : ∀ x, Continuous (f x)) : IsPreirreducible (Set.image2 f s t) := by
  intro U V hU hV
  rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hxU⟩ ⟨_, ⟨x', hx', y', hy', rfl⟩, hxV⟩
  obtain ⟨z, hz, hzU, hzV⟩ := hs _ _ (hU.preimage (hl y)) (hV.preimage (hl y'))
    ⟨x, hx, hxU⟩ ⟨x', hx', hxV⟩
  obtain ⟨w, hw, hwU, hwV⟩ := ht _ _ (hU.preimage (hr z)) (hV.preimage (hr z))
    ⟨y, hy, hzU⟩ ⟨y', hy', hzV⟩
  exact ⟨f z w, ⟨z, hz, w, hw, rfl⟩, hwU, hwV⟩

private theorem preirreducible_subgroup_closure
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (hl : ∀ y : Γ, Continuous (fun x ↦ x * y))
    (hr : ∀ x : Γ, Continuous (fun y ↦ x * y))
    {C : Set Γ} (hC : IsPreirreducible C) (hone : 1 ∈ C) (hinv : C⁻¹ = C) :
    IsPreirreducible (Subgroup.closure C : Set Γ) := by
  have hpow (n : ℕ) : IsPreirreducible (C ^ n) := by
    induction n with
    | zero => simpa only [pow_zero, ← Set.singleton_one] using (isPreirreducible_singleton (x := (1 : Γ)))
    | succ n ih =>
      rw [pow_succ]
      exact preirreducible_image₂ ih hC (· * ·) hl hr
  have hmem (x : Γ) (hx : x ∈ Subgroup.closure C) : ∃ n : ℕ, x ∈ C ^ n := by
    change x ∈ (Subgroup.closure C).toSubmonoid at hx
    rw [Subgroup.closure_toSubmonoid, hinv, union_self] at hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact ⟨1, by simpa using hx⟩
    | one => exact ⟨0, by simp⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨m, hm⟩ := ihx
      obtain ⟨n, hn⟩ := ihy
      exact ⟨m + n, pow_add C m n ▸ Set.mul_mem_mul hm hn⟩
  have hones (n : ℕ) : 1 ∈ C ^ n := by
    simpa using (Set.pow_mem_pow (n := n) hone)
  intro U V hU hV
  rintro ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  obtain ⟨m, hm⟩ := hmem x hx
  obtain ⟨n, hn⟩ := hmem y hy
  have hleft : x ∈ C ^ (m + n) := by
    rw [pow_add]
    simpa using Set.mul_mem_mul hm (hones n)
  have hright : y ∈ C ^ (m + n) := by
    rw [pow_add]
    simpa using Set.mul_mem_mul (hones m) hn
  obtain ⟨z, hz, hzU, hzV⟩ := hpow (m + n) _ _ hU hV ⟨x, hleft, hxU⟩ ⟨y, hright, hyV⟩
  exact ⟨z, Subgroup.pow_subset Subgroup.subset_closure hz, hzU, hzV⟩

private theorem preirreducible_derivedSeries
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [PreirreducibleSpace Γ]
    (hl : ∀ y : Γ, Continuous (fun x ↦ x * y))
    (hr : ∀ x : Γ, Continuous (fun y ↦ x * y))
    (hcl : ∀ y : Γ, Continuous (fun x : Γ ↦ ⁅x, y⁆))
    (hcr : ∀ x : Γ, Continuous (fun y : Γ ↦ ⁅x, y⁆))
    (n : ℕ) : IsPreirreducible (derivedSeries Γ n : Set Γ) := by
  induction n with
  | zero => simpa using (PreirreducibleSpace.isPreirreducible_univ (X := Γ))
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.commutator_def]
    apply preirreducible_subgroup_closure hl hr
    · exact preirreducible_image₂ ih ih (fun (x y : Γ) ↦ ⁅x, y⁆) hcl hcr
    · exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
    · ext x
      change (∃ a ∈ derivedSeries Γ n, ∃ b ∈ derivedSeries Γ n, ⁅a, b⁆ = x⁻¹) ↔
        ∃ a ∈ derivedSeries Γ n, ∃ b ∈ derivedSeries Γ n, ⁅a, b⁆ = x
      constructor <;> rintro ⟨a, ha, b, hb, h⟩ <;> refine ⟨b, hb, a, ha, ?_⟩ <;>
        rw [← commutatorElement_inv a b, h] <;> simp

private theorem subset_one_of_finite_closed_cover
    {X I : Type*} [TopologicalSpace X] {S : Set X} (hS : IsIrreducible S)
    {T : Set I} (hT : T.Finite) (F : I → Set X)
    (hF : ∀ j ∈ T, IsClosed (F j)) (h : S ⊆ ⋃ j ∈ T, F j) :
    ∃ j ∈ T, S ⊆ F j := by
  classical
  let C := hT.toFinset.image F
  have hC : ∀ Z ∈ C, IsClosed Z := by
    intro Z hZ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hZ
    exact hF j (hT.mem_toFinset.mp hj)
  have hSC : S ⊆ ⋃₀ (C : Set (Set X)) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (h hx)
    exact Set.mem_sUnion_of_mem hxj (Finset.mem_image.mpr ⟨j, hT.mem_toFinset.mpr hj, rfl⟩)
  obtain ⟨Z, hZ, hSZ⟩ := isIrreducible_iff_sUnion_isClosed.mp hS C hC hSC
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hZ
  exact ⟨j, hT.mem_toFinset.mp hj, hSZ⟩

private theorem exists_common_eigenvector
    {k I V : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (F : I → Module.End k V) (hcomm : ∀ i j, Commute (F i) (F j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : k, F i v = c • v := by
  classical
  generalize hdim : Module.finrank k V = n
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases hsc : ∀ i, ∃ c : k, F i = c • 1
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun i ↦ ?_⟩
      obtain ⟨c, hc⟩ := hsc i
      exact ⟨c, by simp [hc]⟩
    · push_neg at hsc
      obtain ⟨i, hi⟩ := hsc
      obtain ⟨c, hc⟩ := (F i).exists_eigenvalue
      let W := (F i).eigenspace c
      have hW : W ≠ ⊤ := by
        intro h
        apply hi c
        ext x
        exact Module.End.mem_eigenspace_iff.mp (show x ∈ W from h.symm ▸ Submodule.mem_top)
      letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hc
      have hstable (j : I) : ∀ x ∈ W, F j x ∈ W := by
        intro x hx
        apply Module.End.mem_eigenspace_iff.mpr
        change (F i * F j) x = _
        rw [(hcomm i j).eq]
        change F j (F i x) = _
        rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]
      let F' (j : I) : Module.End k W := (F j).restrict (hstable j)
      have hcomm' (i j : I) : Commute (F' i) (F' j) := by
        show F' i * F' j = F' j * F' i
        ext x
        exact congrArg (fun f : Module.End k V ↦ f x) (hcomm i j).eq
      have hlt : Module.finrank k W < n := hdim ▸ Submodule.finrank_lt hW
      obtain ⟨v, hv, hvF⟩ := ih _ hlt F' hcomm' rfl
      refine ⟨v, fun he ↦ hv (Subtype.ext he), fun j ↦ ?_⟩
      obtain ⟨a, ha⟩ := hvF j
      exact ⟨a, congrArg Subtype.val ha⟩

private theorem rep_apply_injective
    {k Γ V : Type*} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
    (ρ : Representation k Γ V) (g : Γ) : Function.Injective (ρ g) := by
  intro v w h
  have h' := congrArg (ρ g⁻¹) h
  change (ρ g⁻¹ * ρ g) v = (ρ g⁻¹ * ρ g) w at h'
  simpa only [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] using h'

private theorem scalar_of_normal_eigenvector
    {k Γ V : Type*} [Field k] [Group Γ] [TopologicalSpace Γ] [IrreducibleSpace Γ]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k Γ V)
    (hreg : ∀ (v : V) (W : Submodule k V), IsClosed {g | ρ g v ∈ W})
    (hirr : ∀ W : Submodule k V, (∀ g, W ≤ W.comap (ρ g)) → W ≠ ⊥ → W = ⊤)
    (N : Subgroup Γ) [N.Normal] (v : V) (hv : v ≠ 0)
    (he : ∀ h : N, ∃ c : k, ρ h v = c • v) :
    ∀ h ∈ N, ∃ c : k, ρ h = c • 1 := by
  classical
  let S := Set.range (fun g : Γ ↦ ρ g v)
  let W := Submodule.span k S
  have hW (g : Γ) : W ≤ W.comap (ρ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    apply Submodule.subset_span (s := S)
    exact ⟨g * t, by simp only [map_mul, Module.End.mul_apply]⟩
  have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have htop := hirr W hW (fun h ↦ hv ((Submodule.mem_bot k).mp (h ▸ hvW)))
  intro h hh
  let F (c : k) : Set Γ := {g | ρ g v ∈ Module.End.eigenspace (ρ h) c}
  have hF (c : k) : IsClosed (F c) := hreg _ _
  have hcov : (univ : Set Γ) ⊆ ⋃ c ∈ {c : k | Module.End.HasEigenvalue (ρ h) c}, F c := by
    intro g _
    have hin : g⁻¹ * h * g ∈ N := by
      simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem h hh g⁻¹
    obtain ⟨c, hc⟩ := he ⟨g⁻¹ * h * g, hin⟩
    have heig : Module.End.HasEigenvector (ρ h) c (ρ g v) := by
      refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · have heq : g * (g⁻¹ * h * g) = h * g := by group
        have h' := congrArg (ρ g) hc
        simp only [map_smul] at h'
        change (ρ g * ρ (g⁻¹ * h * g)) v = _ at h'
        rw [← map_mul, heq, map_mul] at h'
        exact h'
      · exact fun hzero ↦ hv (rep_apply_injective ρ g (hzero.trans (map_zero _).symm))
    exact Set.mem_iUnion₂.mpr ⟨c, Module.End.hasEigenvalue_of_hasEigenvector heig, heig.1⟩
  obtain ⟨c, _, hc⟩ := subset_one_of_finite_closed_cover (IrreducibleSpace.isIrreducible_univ Γ)
    (Module.End.finite_hasEigenvalue (ρ h)) F (fun c _ ↦ hF c) hcov
  refine ⟨c, LinearMap.ext_on htop ?_⟩
  rintro _ ⟨g, rfl⟩
  exact Module.End.mem_eigenspace_iff.mp (hc (Set.mem_univ g))

private theorem commute_of_scalar_commutators
    {k Γ V : Type*} [Field k] [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k Γ V)
    (hreg : ∀ (v w : V), IsClosed {g | ρ g v = w})
    (N : Subgroup Γ) (hN : IsPreirreducible (N : Set Γ))
    (hcl : ∀ y : Γ, Continuous (fun x : Γ ↦ ⁅x, y⁆))
    (hsc : ∀ a ∈ N, ∀ b ∈ N, ∃ c : k, ρ ⁅a, b⁆ = c • 1)
    (b : Γ) (hb : b ∈ N) (a : Γ) (ha : a ∈ N) :
    Commute (ρ a) (ρ b) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let F (c : k) : Set Γ := {g | ρ ⁅g, b⁆ v = c • v}
  have hF (c : k) : IsClosed (F c) := (hreg v (c • v)).preimage (hcl b)
  let d := Module.finrank k V
  have hd : 0 < d := Module.finrank_pos
  let T : Set k := ↑(Polynomial.nthRootsFinset d (1 : k))
  have hcov : (N : Set Γ) ⊆ ⋃ c ∈ T, F c := by
    intro x hx
    obtain ⟨c, hc⟩ := hsc x hx b hb
    have hdet : LinearMap.det (ρ ⁅x, b⁆) = 1 := by
      let φ := Units.map (LinearMap.det : Module.End k V →* k) |>.comp ρ.toHomUnits
      have hφ : φ ⁅x, b⁆ = 1 := by rw [map_commutatorElement, (Commute.all ..).commutator_eq]
      exact congrArg Units.val hφ
    rw [hc, LinearMap.det_smul, map_one, mul_one] at hdet
    exact Set.mem_iUnion₂.mpr
      ⟨c, (Polynomial.mem_nthRootsFinset hd 1).mpr hdet, by simp [F, hc]⟩
  obtain ⟨c, _, hc⟩ := subset_one_of_finite_closed_cover ⟨⟨1, N.one_mem⟩, hN⟩
    (Finset.finite_toSet _) F (fun c _ ↦ hF c) hcov
  have hone : c = 1 := by
    apply smul_left_injective k hv
    have h := hc N.one_mem
    change ρ ⁅(1 : Γ), b⁆ v = c • v at h
    simpa using h.symm
  obtain ⟨e, he⟩ := hsc a ha b hb
  have heone : e = 1 := by
    apply smul_left_injective k hv
    have h := hc ha
    change ρ ⁅a, b⁆ v = c • v at h
    simpa [he, hone] using h
  have hunit : ρ.toHomUnits ⁅a, b⁆ = 1 := by
    apply Units.ext
    change ρ ⁅a, b⁆ = 1
    simpa [heone] using he
  rw [map_commutatorElement] at hunit
  exact (commutatorElement_eq_one_iff_commute.mp hunit).map (Units.coeHom _)

private theorem scalar_of_irreducible_solvable_rep
    {k Γ V : Type*} [Field k] [IsAlgClosed k] [Group Γ] [TopologicalSpace Γ]
    [IrreducibleSpace Γ] [Group.IsSolvable Γ]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k Γ V)
    (hl : ∀ y : Γ, Continuous (fun x ↦ x * y))
    (hr : ∀ x : Γ, Continuous (fun y ↦ x * y))
    (hcl : ∀ y : Γ, Continuous (fun x : Γ ↦ ⁅x, y⁆))
    (hcr : ∀ x : Γ, Continuous (fun y : Γ ↦ ⁅x, y⁆))
    (hreg : ∀ (v w : V) (W : Submodule k V), IsClosed {g | ρ g v - w ∈ W})
    (hirr : ∀ W : Submodule k V, (∀ g, W ≤ W.comap (ρ g)) → W ≠ ⊥ → W = ⊤) :
    ∀ g, ∃ c : k, ρ g = c • 1 := by
  have hclosed (v w : V) : IsClosed {g | ρ g v = w} := by
    simpa only [Submodule.mem_bot, sub_eq_zero] using hreg v w ⊥
  have hsub (v : V) (W : Submodule k V) : IsClosed {g | ρ g v ∈ W} := by
    simpa only [sub_zero] using hreg v 0 W
  let P (n : ℕ) := ∀ g ∈ derivedSeries Γ n, ∃ c : k, ρ g = c • 1
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := Γ)
  have hlast : P n := by
    intro g hg
    rw [hn, Subgroup.mem_bot] at hg
    exact ⟨1, by simp [hg]⟩
  have hstep (m : ℕ) (h : P (m + 1)) : P m := by
    let N := derivedSeries Γ m
    letI : N.Normal := derivedSeries_normal Γ m
    have hcomm (a b : N) : Commute (ρ a) (ρ b) :=
      commute_of_scalar_commutators ρ hclosed N (preirreducible_derivedSeries hl hr hcl hcr m)
        hcl (fun x hx y hy ↦ h _ (Subgroup.commutator_mem_commutator hx hy)) b b.2 a a.2
    obtain ⟨v, hv, he⟩ := exists_common_eigenvector (fun a : N ↦ ρ a) hcomm
    exact scalar_of_normal_eigenvector ρ hsub hirr N v hv he
  have hzero : P 0 := Nat.decreasingInduction' (fun m _ _ ↦ hstep m) (Nat.zero_le n) hlast
  exact fun g ↦ hzero g (by simp)

private theorem regular_solvable_rep_exists_eigenvector
    {k Γ V : Type*} [Field k] [IsAlgClosed k] [Group Γ] [TopologicalSpace Γ]
    [IrreducibleSpace Γ] [Group.IsSolvable Γ]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k Γ V)
    (hl : ∀ y : Γ, Continuous (fun x ↦ x * y))
    (hr : ∀ x : Γ, Continuous (fun y ↦ x * y))
    (hcl : ∀ y : Γ, Continuous (fun x : Γ ↦ ⁅x, y⁆))
    (hcr : ∀ x : Γ, Continuous (fun y : Γ ↦ ⁅x, y⁆))
    (hreg : ∀ (v w : V) (W : Submodule k V), IsClosed {g | ρ g v - w ∈ W}) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ∃ c : k, ρ g v = c • v := by
  classical
  generalize hdim : Module.finrank k V = n
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases hV : ∀ W : Submodule k V, (∀ g, W ≤ W.comap (ρ g)) → W ≠ ⊥ → W = ⊤
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun g ↦ ?_⟩
      obtain ⟨c, hc⟩ := scalar_of_irreducible_solvable_rep ρ hl hr hcl hcr hreg hV g
      exact ⟨c, by simp [hc]⟩
    · push_neg at hV
      obtain ⟨W, hW, hbot, htop⟩ := hV
      letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hbot
      let ρ' := ρ.subrepresentation W hW
      have hreg' (v w : W) (U : Submodule k W) :
          IsClosed {g | ρ' g v - w ∈ U} := by
        have h := hreg v w (U.map W.subtype)
        convert h using 1
        ext g
        change ρ' g v - w ∈ U ↔ W.subtype (ρ' g v - w) ∈ U.map W.subtype
        constructor
        · exact Submodule.mem_map_of_mem
        · rintro ⟨u, hu, he⟩
          exact W.injective_subtype he ▸ hu
      have hlt : Module.finrank k W < n := hdim ▸ Submodule.finrank_lt htop
      obtain ⟨v, hv, he⟩ := ih _ hlt ρ' hreg' rfl
      refine ⟨v, fun h ↦ hv (Subtype.ext h), fun g ↦ ?_⟩
      obtain ⟨c, hc⟩ := he g
      exact ⟨c, congrArg Subtype.val hc⟩

private noncomputable def complexPointTopology (X : ComplexSchemes) : TopologicalSpace (ComplexPoint ⟶ X) :=
  TopologicalSpace.induced (fun p : ComplexPoint ⟶ X ↦ p.left (IsLocalRing.closedPoint ℂ))
    inferInstance

private theorem complexPoint_range (X : ComplexSchemes) [LocallyOfFiniteType X.hom] :
    Set.range (fun p : ComplexPoint ⟶ X ↦ p.left (IsLocalRing.closedPoint ℂ)) =
      closedPoints X.left := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ((pointEquivClosedPoint X.hom) ⟨p.left, p.w⟩).property
  · intro hx
    exact ⟨Over.homMk _ (pointOfClosedPoint_comp X.hom x hx),
      pointOfClosedPoint_apply _ _ _ _⟩

private theorem irreducible_complexPointTopology (X : ComplexSchemes)
    [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left] :
    @IrreducibleSpace (ComplexPoint ⟶ X) (complexPointTopology X) := by
  letI := complexPointTopology X
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let f (p : ComplexPoint ⟶ X) := p.left (IsLocalRing.closedPoint ℂ)
  have h : IsIrreducible (Set.range f) := by
    rw [← isIrreducible_iff_closure, complexPoint_range, closure_closedPoints]
    exact IrreducibleSpace.isIrreducible_univ _
  apply (irreducibleSpace_def _).mpr
  refine ⟨?_, ?_⟩
  · exact range_nonempty_iff_nonempty.mp h.nonempty |>.elim (fun p ↦ ⟨p, mem_univ p⟩)
  · rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨x, _, hx⟩ ⟨y, _, hy⟩
    obtain ⟨_, ⟨p, rfl⟩, hpU, hpV⟩ := h.isPreirreducible U V hU hV
      ⟨f x, mem_range_self x, hx⟩ ⟨f y, mem_range_self y, hy⟩
    exact ⟨p, mem_univ _, hpU, hpV⟩

private theorem continuous_comp_complexPoints {X Y : ComplexSchemes} (f : X ⟶ Y) :
    @Continuous _ _ (complexPointTopology X) (complexPointTopology Y)
      (fun p : ComplexPoint ⟶ X ↦ p ≫ f) := by
  letI := complexPointTopology X
  have h : Continuous (fun p : ComplexPoint ⟶ X ↦ p.left (IsLocalRing.closedPoint ℂ)) :=
    continuous_induced_dom
  exact continuous_induced_rng.mpr (f.left.continuous.comp h)

private noncomputable def pointEval {X : ComplexSchemes} (p : ComplexPoint ⟶ X) :
    Γ(X.left, ⊤) →+* ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp p.left.appTop.hom

private noncomputable def constantSection (X : ComplexSchemes) :
    ℂ →+* Γ(X.left, ⊤) :=
  X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

private theorem pointEval_comp {X Y : ComplexSchemes}
    (p : ComplexPoint ⟶ X) (f : X ⟶ Y) (r : Γ(Y.left, ⊤)) :
    pointEval (p ≫ f) r = pointEval p (f.left.appTop r) := by
  change (Scheme.ΓSpecIso _).hom ((p.left ≫ f.left).appTop r) = _
  rw [Scheme.Hom.comp_appTop]
  rfl

private theorem pointEval_constant {X : ComplexSchemes}
    (p : ComplexPoint ⟶ X) (a : ℂ) :
    pointEval p (constantSection X a) = a := by
  have h := p.w
  change p.left ≫ X.hom = 𝟙 _ at h
  change (Scheme.ΓSpecIso _).hom (p.left.appTop (X.hom.appTop ((Scheme.ΓSpecIso _).inv a))) = a
  have hh := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at hh
  have hh' := congrArg (fun f : Γ(Over.left ComplexPoint, ⊤) ⟶ Γ(Over.left ComplexPoint, ⊤) ↦
    f ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a)) hh
  simp only [CommRingCat.comp_apply, CommRingCat.id_apply] at hh'
  simp only [CommRingCat.comp_apply, hh', Iso.inv_hom_id_apply]

private theorem pointEval_ne_zero_iff {X : ComplexSchemes}
    (p : ComplexPoint ⟶ X) (r : Γ(X.left, ⊤)) :
    pointEval p r ≠ 0 ↔ p.left (IsLocalRing.closedPoint ℂ) ∈ X.left.basicOpen r := by
  change pointEval p r ≠ 0 ↔
    IsLocalRing.closedPoint ℂ ∈ p.left ⁻¹ᵁ X.left.basicOpen r
  rw [Scheme.preimage_basicOpen_top]
  change pointEval p r ≠ 0 ↔
    IsLocalRing.closedPoint ℂ ∈ (Spec (CommRingCat.of ℂ)).basicOpen (p.left.appTop r)
  rw [basicOpen_eq_of_affine']
  change pointEval p r ≠ 0 ↔ pointEval p r ∉ (IsLocalRing.closedPoint ℂ).asIdeal
  change pointEval p r ≠ 0 ↔ pointEval p r ∉ IsLocalRing.maximalIdeal ℂ
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

private theorem pointEval_zero_closed {X : ComplexSchemes} (r : Γ(X.left, ⊤)) :
    @IsClosed _ (complexPointTopology X) {p | pointEval p r = 0} := by
  letI := complexPointTopology X
  have h : Continuous (fun p : ComplexPoint ⟶ X ↦ p.left (IsLocalRing.closedPoint ℂ)) :=
    continuous_induced_dom
  convert (X.left.basicOpen r).isOpen.isClosed_compl.preimage h using 1
  ext p
  change pointEval p r = 0 ↔ ¬ p.left (IsLocalRing.closedPoint ℂ) ∈ X.left.basicOpen r
  simpa only [not_ne_iff] using
    not_congr (pointEval_ne_zero_iff p r)

private theorem complexPoints_ext {X Y : ComplexSchemes}
    (hX : IsAffineVariety X) (hY : IsAffineVariety Y)
    {f g : X ⟶ Y} (h : ∀ p : ComplexPoint ⟶ X, p ≫ f = p ≫ g) : f = g := by
  letI : IsAffine Y.left := hY.1
  letI : IsSeparated Y.hom := by letI : IsAffineHom Y.hom := inferInstance; infer_instance
  letI : LocallyOfFiniteType Y.hom := hY.2.2
  letI : IsReduced X.left := hX.2.1
  letI : LocallyOfFiniteType X.hom := hX.2.2
  letI : LocallyOfFiniteType (f.left ≫ Y.hom) := f.w.symm ▸ hX.2.2
  apply Over.OverMorphism.ext
  refine ext_of_apply_eq Y.hom univ isOpen_univ.isLocallyClosed dense_univ ?_ (f.w.trans g.w.symm)
  intro x _ hx
  let p : ComplexPoint ⟶ X := Over.homMk _ (pointOfClosedPoint_comp X.hom x hx)
  have hp : p.left (IsLocalRing.closedPoint ℂ) = x := pointOfClosedPoint_apply _ _ _ _
  have hfg := congrArg (fun q : ComplexPoint ⟶ Y ↦ q.left (IsLocalRing.closedPoint ℂ)) (h p)
  change f.left (p.left (IsLocalRing.closedPoint ℂ)) =
    g.left (p.left (IsLocalRing.closedPoint ℂ)) at hfg
  simpa only [hp] using hfg

private theorem continuous_complexPoints_word
    {G : ComplexSchemes} [GrpObj G] (b : ComplexPoint ⟶ G) :
    letI := complexPointTopology G
    (Continuous (fun a : ComplexPoint ⟶ G ↦ a * b)) ∧
    (Continuous (fun a : ComplexPoint ⟶ G ↦ b * a)) ∧
    (Continuous (fun a : ComplexPoint ⟶ G ↦ ⁅a, b⁆)) ∧
    (Continuous (fun a : ComplexPoint ⟶ G ↦ ⁅b, a⁆)) := by
  letI := complexPointTopology G
  let b' := toUnit G ≫ b
  have hc (w : G ⟶ G) := continuous_comp_complexPoints w
  have hconst (p : ComplexPoint ⟶ G) : p ≫ b' = b := by
    have h : p ≫ toUnit G = 𝟙 ComplexPoint := Subsingleton.elim _ _
    simp only [b', ← Category.assoc, h, Category.id_comp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [MonObj.comp_mul, Category.comp_id, hconst] using hc ((𝟙 G) * b')
  · simpa only [MonObj.comp_mul, Category.comp_id, hconst] using hc (b' * (𝟙 G))
  · simpa only [commutatorElement_def, MonObj.comp_mul, GrpObj.comp_inv,
      Category.comp_id, hconst] using hc (⁅(𝟙 G), b'⁆)
  · simpa only [commutatorElement_def, MonObj.comp_mul, GrpObj.comp_inv,
      Category.comp_id, hconst] using hc (⁅b', (𝟙 G)⁆)

private theorem regular_representation_closed
    {G : ComplexSchemes} [GrpObj G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ComplexPoint ⟶ G) V)
    (hρ : ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤), ∀ g, pointEval g r = l (ρ g v))
    (v w : V) (W : Submodule ℂ V) :
    @IsClosed _ (complexPointTopology G) {g | ρ g v - w ∈ W} := by
  classical
  letI := complexPointTopology G
  let L := {l : V →ₗ[ℂ] ℂ // W.map l = ⊥}
  choose r hr using hρ v
  have he : {g | ρ g v - w ∈ W} =
      ⋂ l : L, {g | pointEval g (r l.1 - constantSection G (l.1 w)) = 0} := by
    ext g
    simp only [mem_setOf_eq, mem_iInter, map_sub, hr, pointEval_constant, sub_eq_zero]
    constructor
    · intro hg l
      rw [← sub_eq_zero, ← map_sub]
      have hm : l.1 (ρ g v - w) ∈ W.map l.1 := Submodule.mem_map_of_mem hg
      rwa [l.2, Submodule.mem_bot] at hm
    · intro hg
      by_contra hn
      obtain ⟨l, hnon, hl⟩ := W.exists_dual_map_eq_bot_of_notMem hn inferInstance
      exact hnon (by rw [map_sub, hg ⟨l, hl⟩, sub_self])
  rw [he]
  exact isClosed_iInter fun l ↦ pointEval_zero_closed _

private theorem regular_solvable_rep_extends_character
    {k Γ : Type*} [Field k] [IsAlgClosed k] [Group Γ] [Group.IsSolvable Γ]
    [TopologicalSpace Γ] [IrreducibleSpace Γ]
    (hl : ∀ b : Γ, Continuous (fun a : Γ ↦ a * b))
    (hr : ∀ a : Γ, Continuous (fun b : Γ ↦ a * b))
    (hcl : ∀ b : Γ, Continuous (fun a : Γ ↦ ⁅a, b⁆))
    (hcr : ∀ a : Γ, Continuous (fun b : Γ ↦ ⁅a, b⁆))
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k Γ V)
    (hreg : ∀ (v w : V) (W : Submodule k V), IsClosed {g | ρ g v - w ∈ W})
    (K : Set Γ) (χ : Γ → k) (v : V) (hv : v ≠ 0)
    (hχ : ∀ a ∈ K, ρ a v = χ a • v) :
    ∃ ψ : Γ →* k, (∀ a ∈ K, ψ a = χ a) ∧
      ∃ (u : V) (l : V →ₗ[k] k), ∀ g, ψ g = l (ρ g u) := by
  classical
  let n := Module.finrank k V
  have hdim : Module.finrank k V = n := rfl
  clear_value n
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    letI : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
    obtain ⟨u, hu, heig⟩ := regular_solvable_rep_exists_eigenvector ρ hl hr hcl hcr hreg
    choose α hα using heig
    let L : Submodule k V := Submodule.span k {u}
    have hL (g : Γ) : L ≤ L.comap (ρ g) := by
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change ρ g (c • u) ∈ L
      rw [map_smul, hα]
      exact L.smul_mem _ (L.smul_mem _ (Submodule.mem_span_singleton_self u))
    by_cases hvL : v ∈ L
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvL
      have hev (g : Γ) : ρ g v = α g • v := by
        rw [← hc, map_smul, hα, smul_comm]
      obtain ⟨l, hnorm⟩ := Module.Projective.exists_dual_eq_one k hv
      have he (g : Γ) : l (ρ g v) = α g := by
        rw [hev, map_smul, hnorm, smul_eq_mul, mul_one]
      let ψ : Γ →* k :=
        { toFun := fun g ↦ l (ρ g v)
          map_one' := by rw [map_one]; exact hnorm
          map_mul' := fun g h ↦ by
            calc
              l (ρ (g * h) v) = α h • l (ρ g v) := by
                rw [map_mul, Module.End.mul_apply, hev h, map_smul, map_smul]
              _ = l (ρ g v) * l (ρ h v) := by rw [he h, smul_eq_mul, mul_comm] }
      refine ⟨ψ, fun a ha ↦ ?_, v, l, fun _ ↦ rfl⟩
      change l (ρ a v) = χ a
      rw [hχ a ha, map_smul, hnorm, smul_eq_mul, mul_one]
    · let ρ' := ρ.quotient L hL
      have hquot (g : Γ) (w : V) : ρ' g (L.mkQ w) = L.mkQ (ρ g w) := rfl
      have hreg' (x y : V ⧸ L) (W : Submodule k (V ⧸ L)) :
          IsClosed {g | ρ' g x - y ∈ W} := by
        obtain ⟨x, rfl⟩ := L.mkQ_surjective x
        obtain ⟨y, rfl⟩ := L.mkQ_surjective y
        simpa only [hquot, Submodule.mem_comap, map_sub] using hreg x y (W.comap L.mkQ)
      have hv' : L.mkQ v ≠ 0 := by simpa [Submodule.mkQ_apply] using hvL
      have hχ' (a : Γ) (ha : a ∈ K) : ρ' a (L.mkQ v) = χ a • L.mkQ v := by
        rw [hquot, hχ a ha, map_smul]
      have hdimL : Module.finrank k L = 1 := finrank_span_singleton hu
      have hlt : Module.finrank k (V ⧸ L) < n := by
        have h := L.finrank_quotient_add_finrank
        rw [hdimL, hdim] at h
        omega
      obtain ⟨ψ, hψ, w, l, hlw⟩ := ih _ hlt ρ' hreg' (L.mkQ v) hv' hχ' rfl
      obtain ⟨w, rfl⟩ := L.mkQ_surjective w
      exact ⟨ψ, hψ, w, l.comp L.mkQ, fun g ↦ by rw [hlw, hquot]; rfl⟩

private theorem complex_regular_rep_exists_eigenvector
    {G : ComplexSchemes} [GrpObj G] [Group.IsSolvable (ComplexPoint ⟶ G)]
    [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (ComplexPoint ⟶ G) V)
    (hρ : ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤), ∀ g, pointEval g r = l (ρ g v)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ∃ c : ℂ, ρ g v = c • v := by
  letI := complexPointTopology G
  letI := irreducible_complexPointTopology G
  exact regular_solvable_rep_exists_eigenvector ρ
    (fun g ↦ (continuous_complexPoints_word g).1)
    (fun g ↦ (continuous_complexPoints_word g).2.1)
    (fun g ↦ (continuous_complexPoints_word g).2.2.1)
    (fun g ↦ (continuous_complexPoints_word g).2.2.2)
    (regular_representation_closed ρ hρ)
open scoped TensorProduct

private theorem appTop_spec_map {A B : CommRingCat} (f : A ⟶ B) (x : A) :
    (Scheme.ΓSpecIso B).hom ((Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x)) = f x := by
  have h := Scheme.toSpecΓ_naturality (Spec.map f)
  rw [← SpecMap_ΓSpecIso_hom, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, ← Spec.map_comp] at h
  have hh := Spec.map_injective h
  have hh' := congrArg (fun g : Γ(Spec A, ⊤) ⟶ B ↦ g ((Scheme.ΓSpecIso A).inv x)) hh
  simpa only [CommRingCat.comp_apply, Iso.inv_hom_id_apply] using hh'.symm

set_option maxHeartbeats 800000 in
private theorem exists_finite_cross_sections (X Y : ComplexSchemes)
    [IsAffine X.left] [IsAffine Y.left] (r : Γ((X ⊗ Y).left, ⊤)) :
    ∃ (n : ℕ) (s : Fin n → Γ(X.left, ⊤)) (t : Fin n → Γ(Y.left, ⊤)),
      r = ∑ i, (fst X Y).left.appTop (s i) * (snd X Y).left.appTop (t i) := by
  classical
  let R := CommRingCat.of ℂ
  obtain ⟨A, ⟨eX⟩⟩ := (essImage_algSpec (R := R) (G := X)).mpr inferInstance
  obtain ⟨B, ⟨eY⟩⟩ := (essImage_algSpec (R := R) (G := Y)).mpr inferInstance
  let K := CommRingCat.of (A.unop ⊗[ℂ] B.unop)
  let e : Spec K ≅ (X ⊗ Y).left := (pullbackSpecIso R A.unop B.unop).symm ≪≫
    (Over.forget _).mapIso (MonoidalCategory.tensorIso eX eY)
  let ev : Γ((X ⊗ Y).left, ⊤) ⟶ K := e.hom.appTop ≫ (Scheme.ΓSpecIso K).hom
  letI : IsIso e.hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.hom.op))
  letI : IsIso ev := IsIso.comp_isIso
  obtain ⟨n, s, t, he⟩ := TensorProduct.exists_sum_tmul_eq (ev r)
  let s' (i : Fin n) := eX.inv.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.unop)).inv (s i))
  let t' (i : Fin n) := eY.inv.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of B.unop)).inv (t i))
  refine ⟨n, s', t', ?_⟩
  apply (ConcreteCategory.bijective_of_isIso ev).1
  rw [map_sum, he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul]
  have hs : e.hom ≫ (fst X Y).left ≫ eX.inv.left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        A.unop →+* (A.unop ⊗[ℂ] B.unop))) := by
    change (pullbackSpecIso R A.unop B.unop).inv ≫
      (((eX.hom ⊗ₘ eY.hom) ≫ fst X Y) ≫ eX.inv).left = _
    simp only [tensorHom_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact pullbackSpecIso_inv_fst R A.unop B.unop
  have ht : e.hom ≫ (snd X Y).left ≫ eY.inv.left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        B.unop →ₐ[ℂ] (A.unop ⊗[ℂ] B.unop)).toRingHom) := by
    change (pullbackSpecIso R A.unop B.unop).inv ≫
      (((eX.hom ⊗ₘ eY.hom) ≫ snd X Y) ≫ eY.inv).left = _
    simp only [tensorHom_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact pullbackSpecIso_inv_snd R A.unop B.unop
  have h1 : ev ((fst X Y).left.appTop (s' i)) = s i ⊗ₜ[ℂ] (1 : B.unop) := by
    dsimp only [ev, s']
    have hh := congrArg (fun f : Spec K ⟶ ((algSpec R).obj A).left ↦
      f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.unop)).inv (s i))) hs
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hh
    rw [CommRingCat.comp_apply]
    refine (congrArg (fun z : Γ(Spec K, ⊤) ↦ (Scheme.ΓSpecIso K).hom z) hh).trans ?_
    exact appTop_spec_map (A := CommRingCat.of A.unop) (B := K)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        A.unop →+* (A.unop ⊗[ℂ] B.unop))) (s i)
  have h2 : ev ((snd X Y).left.appTop (t' i)) = (1 : A.unop) ⊗ₜ[ℂ] t i := by
    dsimp only [ev, t']
    have hh := congrArg (fun f : Spec K ⟶ ((algSpec R).obj B).left ↦
      f.appTop ((Scheme.ΓSpecIso (CommRingCat.of B.unop)).inv (t i))) ht
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hh
    rw [CommRingCat.comp_apply]
    refine (congrArg (fun z : Γ(Spec K, ⊤) ↦ (Scheme.ΓSpecIso K).hom z) hh).trans ?_
    exact appTop_spec_map (A := CommRingCat.of B.unop) (B := K)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        B.unop →ₐ[ℂ] (A.unop ⊗[ℂ] B.unop)).toRingHom) (t i)
  rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private noncomputable def functionTranslateRep (k Γ Y : Type*) [Field k] [Group Γ]
    [MulAction Γ Y] : Representation k Γ (Y → k) where
  toFun g :=
    { toFun f := fun y ↦ f (g⁻¹ • y)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext f y
    change f ((1 : Γ)⁻¹ • y) = f y
    simp
  map_mul' g h := by
    ext f y
    change f ((g * h)⁻¹ • y) = f (h⁻¹ • g⁻¹ • y)
    rw [mul_inv_rev, mul_smul]

private theorem finite_translate_subrepresentation
    {G : ComplexSchemes} [GrpObj G] {Y : Type*} [MulAction (ComplexPoint ⟶ G) Y]
    (A : Submodule ℂ (Y → ℂ))
    (hstable : ∀ g f, f ∈ A → functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g f ∈ A)
    (hfinite : ∀ f ∈ A, ∃ (n : ℕ) (r : Fin n → Γ(G.left, ⊤)) (b : Fin n → (Y → ℂ)),
      ∀ g, functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g f = ∑ i, pointEval g (r i) • b i)
    (f : Y → ℂ) (hf : f ∈ A) :
    ∃ (W : Submodule ℂ (Y → ℂ)) (hW : ∀ g, W ≤ W.comap (functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g)),
      f ∈ W ∧ W ≤ A ∧ Module.Finite ℂ W ∧
      ∀ (w : W) (l : W →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤),
        ∀ g, pointEval g r = l (((functionTranslateRep ℂ (ComplexPoint ⟶ G) Y).subrepresentation W hW) g w) := by
  classical
  let ρ := functionTranslateRep ℂ (ComplexPoint ⟶ G) Y
  let W := Submodule.span ℂ (range fun g ↦ ρ g f)
  have hfW : f ∈ W := by
    have h : ρ 1 f ∈ W := Submodule.subset_span (mem_range_self _)
    rwa [map_one, Module.End.one_apply] at h
  have hW (g : ComplexPoint ⟶ G) : W ≤ W.comap (ρ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change ρ g (ρ h f) ∈ W
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span (mem_range_self (g * h))
  have hWA : W ≤ A := Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hstable g f hf)
  obtain ⟨n, r, b, hb⟩ := hfinite f hf
  have hWL : W ≤ Submodule.span ℂ (range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change ρ g f ∈ Submodule.span ℂ (range b)
    rw [show ρ g f = _ from hb g]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  letI : Module.Finite ℂ (Submodule.span ℂ (range b)) := Module.Finite.span_of_finite _ (finite_range b)
  letI : Module.Finite ℂ W := Module.Finite.of_injective (Submodule.inclusion hWL)
    (Submodule.inclusion_injective hWL)
  refine ⟨W, hW, hfW, hWA, inferInstance, fun w l ↦ ?_⟩
  obtain ⟨L, hL⟩ := l.exists_extend
  obtain ⟨m, s, c, hc⟩ := hfinite w (hWA w.2)
  refine ⟨∑ i, constantSection G (L (c i)) * s i, fun g ↦ ?_⟩
  have hLg : L (ρ g w) = l (((ρ.subrepresentation W hW) g w)) :=
    DFunLike.congr_fun hL ((ρ.subrepresentation W hW) g w)
  rw [← hLg, show ρ g (w : Y → ℂ) = _ from hc g, map_sum, map_sum]
  simp only [map_mul, pointEval_constant, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem regular_translate_has_eigenfunction
    {G : ComplexSchemes} [GrpObj G] [Group.IsSolvable (ComplexPoint ⟶ G)]
    [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]
    {Y : Type*} [MulAction (ComplexPoint ⟶ G) Y]
    (A : Submodule ℂ (Y → ℂ))
    (hstable : ∀ g f, f ∈ A → functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g f ∈ A)
    (hfinite : ∀ f ∈ A, ∃ (n : ℕ) (r : Fin n → Γ(G.left, ⊤)) (b : Fin n → (Y → ℂ)),
      ∀ g, functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g f = ∑ i, pointEval g (r i) • b i)
    (f : Y → ℂ) (hf : f ∈ A) (hne : f ≠ 0) :
    ∃ f' ∈ A, f' ≠ 0 ∧ ∀ g : ComplexPoint ⟶ G, ∃ c : ℂ, ∀ y : Y, f' (g • y) = c * f' y := by
  obtain ⟨W, hW, hfW, hWA, hWfin, hreg⟩ := finite_translate_subrepresentation A hstable hfinite f hf
  letI : Module.Finite ℂ W := hWfin
  letI : Nontrivial W := ⟨⟨⟨f, hfW⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  obtain ⟨w, hw, h⟩ := complex_regular_rep_exists_eigenvector
    ((functionTranslateRep ℂ (ComplexPoint ⟶ G) Y).subrepresentation W hW) hreg
  refine ⟨w, hWA w.2, fun he ↦ hw (Subtype.ext he), fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := h g⁻¹
  refine ⟨c, fun y ↦ ?_⟩
  have he := congrArg (fun z : W ↦ (z : Y → ℂ) y) hc
  change (w : Y → ℂ) ((g⁻¹)⁻¹ • y) = c * (w : Y → ℂ) y at he
  simpa only [inv_inv] using he
private theorem cosetProjection_of_principal_orbit
    {G H Q V : ComplexSchemes} [GrpObj G]
    (i : H ⟶ G) (hQ : IsAffineVariety Q) (f : G ⟶ V) (a : G ⊗ V ⟶ V)
    (q : G ⟶ Q) (j : Q ⟶ V) [IsClosedImmersion j.left] [Smooth q.left]
    (hfac : q ≫ j = f)
    (hequiv : ∀ {T : ComplexSchemes} (g h : T ⟶ G),
      (g * h) ≫ f = lift g (h ≫ f) ≫ a)
    (hfiber : IsPullback i (toUnit H) f (MonObj.one ≫ f))
    (r : Γ(Q.left, ⊤)) (hr : range q.left = Q.left.basicOpen r) :
    ∃ (Q' : ComplexSchemes) (q' : G ⟶ Q'), IsAffineVariety Q' ∧ IsCosetProjection i q' := by
  letI : IsAffine Q.left := hQ.1
  letI : IsReduced Q.left := hQ.2.1
  letI : LocallyOfFiniteType Q.hom := hQ.2.2
  let U := Q.left.basicOpen r
  let Q' : ComplexSchemes := Over.mk (U.ι ≫ Q.hom)
  let k : Q' ⟶ Q := Over.homMk U.ι
  have hU : range U.ι = (U : Set Q.left) := by exact U.range_ι
  have hsub : range q.left ⊆ range U.ι := (hr.trans hU.symm).le
  let q' : G ⟶ Q' := Over.homMk (IsOpenImmersion.lift U.ι q.left hsub) (by
    change IsOpenImmersion.lift U.ι q.left hsub ≫ U.ι ≫ Q.hom = G.hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac, q.w])
  have hcomp : q' ≫ k = q := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hQ' : IsAffineVariety Q' := ⟨(isAffineOpen_top Q.left).basicOpen r,
    inferInstanceAs (IsReduced U.toScheme),
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Q.hom))⟩
  letI : Smooth q'.left := by
    have hp := IsOpenImmersion.isPullback_lift_id q.left U.ι hsub
    exact MorphismProperty.of_isPullback hp.flip inferInstance
  have hsur : Surjective q'.left := by
    constructor
    intro x
    have hx : U.ι x ∈ range q.left := (hr.trans hU.symm).ge (mem_range_self x)
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, U.ι.isOpenEmbedding.injective ?_⟩
    change (IsOpenImmersion.lift U.ι q.left hsub ≫ U.ι) y = U.ι x
    rwa [IsOpenImmersion.lift_fac]
  letI : Mono (k ≫ j) := by
    apply (Over.forget _).mono_of_mono_map
    change Mono (U.ι ≫ j.left)
    infer_instance
  have hp := orbit_pullback_of_stabilizer i f a hequiv hfiber
  have hfac' : q' ≫ k ≫ j = f := by rw [← Category.assoc, hcomp, hfac]
  refine ⟨Q', q', hQ', inferInstance, hsur, ?_⟩
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfFactors f f (k ≫ j)
    q' q' hfac' hfac' hp.cone hp.isLimit)

private noncomputable def regularPointSubmodule (X : ComplexSchemes) :
    Submodule ℂ ((ComplexPoint ⟶ X) → ℂ) where
  carrier := range (fun r : Γ(X.left, ⊤) ↦ fun p ↦ pointEval p r)
  zero_mem' := ⟨0, funext fun p ↦ map_zero (pointEval p)⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, funext fun p ↦ map_add (pointEval p) r s⟩
  smul_mem' := by
    rintro c _ ⟨r, rfl⟩
    exact ⟨constantSection X c * r, funext fun p ↦ by
      simp only [map_mul, pointEval_constant, Pi.smul_apply, smul_eq_mul]⟩

private theorem affine_action_translate_decomposition
    {G Q V : ComplexSchemes} [GrpObj G] [IsAffine G.left] [IsAffine V.left]
    [MulAction (ComplexPoint ⟶ G) (ComplexPoint ⟶ Q)]
    (a : G ⊗ V ⟶ V) (j : Q ⟶ V)
    (ha : ∀ (g : ComplexPoint ⟶ G) (p : ComplexPoint ⟶ Q), (g • p) ≫ j = lift g (p ≫ j) ≫ a)
    (r : Γ(V.left, ⊤)) :
    ∃ (n : ℕ) (s : Fin n → Γ(G.left, ⊤)) (t : Fin n → Γ(Q.left, ⊤)),
      ∀ g p, pointEval ((g⁻¹ • p) ≫ j) r = ∑ i, pointEval g (s i) * pointEval p (t i) := by
  obtain ⟨n, s, t, hst⟩ := exists_finite_cross_sections G V (a.left.appTop r)
  refine ⟨n, fun l ↦ (GrpObj.inv : G ⟶ G).left.appTop (s l),
    fun l ↦ j.left.appTop (t l), fun g p ↦ ?_⟩
  rw [ha, pointEval_comp, hst, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [map_mul, ← pointEval_comp, ← pointEval_comp,
    lift_fst, lift_snd, ← pointEval_comp, ← pointEval_comp]
  rfl

private theorem orbit_image_points_have_action
    {G Q V : ComplexSchemes} [GrpObj G] (q : G ⟶ Q) (j : Q ⟶ V)
    [IsClosedImmersion j.left] [IsReduced Q.left]
    (a : G ⊗ V ⟶ V) (f : G ⟶ V) (hq : DenseRange q.left) (hfac : q ≫ j = f)
    (hu : ∀ {T : ComplexSchemes} (x : T ⟶ V), lift (1 : T ⟶ G) x ≫ a = x)
    (hm : ∀ {T : ComplexSchemes} (g h : T ⟶ G) (x : T ⟶ V),
      lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a)
    (hequiv : ∀ {T : ComplexSchemes} (g h : T ⟶ G),
      (g * h) ≫ f = lift g (h ≫ f) ≫ a) :
    ∃ act : MulAction (ComplexPoint ⟶ G) (ComplexPoint ⟶ Q),
      letI := act
      ∀ g : ComplexPoint ⟶ G, ∀ p : ComplexPoint ⟶ Q, (g • p) ≫ j = lift g (p ≫ j) ≫ a := by
  classical
  letI : Mono j := (Over.forget _).mono_of_mono_map (f := j) (inferInstanceAs (Mono j.left))
  have htranslate (g : ComplexPoint ⟶ G) :
      ∃ u : Q ⟶ Q, u ≫ j = j ≫ lift (toUnit V ≫ g) (𝟙 V) ≫ a := by
    let α := actionTranslation (MonObj.mul : G ⊗ G ⟶ G)
      (fun _ ↦ one_mul _) (fun _ _ _ ↦ mul_assoc ..) g
    let β := actionTranslation a hu hm g
    have he : α.hom ≫ f = f ≫ β.hom := by
      change (lift (toUnit G ≫ g) (𝟙 G) ≫ MonObj.mul) ≫ f =
        f ≫ lift (toUnit V ≫ g) (𝟙 V) ≫ a
      rw [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id]
      exact hequiv (toUnit G ≫ g) (𝟙 G)
    obtain ⟨w, _, hw⟩ := restrict_image_translation q j hq α β
      (by rw [hfac, ← Category.assoc, hfac, he])
    exact ⟨w.hom, hw⟩
  choose u h_u using htranslate
  have hpt (g : ComplexPoint ⟶ G) (p : ComplexPoint ⟶ Q) :
      (p ≫ u g) ≫ j = lift g (p ≫ j) ≫ a := by
    rw [Category.assoc, h_u, ← Category.assoc p j]
    have hid : toUnit ComplexPoint = 𝟙 ComplexPoint := Subsingleton.elim _ _
    simp only [comp_lift_assoc, comp_toUnit_assoc, Category.comp_id, hid, Category.id_comp]
  refine ⟨{ smul := fun g p ↦ p ≫ u g, one_smul := ?_, mul_smul := ?_ }, hpt⟩
  · intro g h p
    change p ≫ u (g * h) = (p ≫ u h) ≫ u g
    apply (cancel_mono j).mp
    simp only [hpt, hm]
  · intro p
    change p ≫ u 1 = p
    apply (cancel_mono j).mp
    rw [hpt, hu]

private theorem affine_solvable_orbit_principal
    {G Q V : ComplexSchemes} [GrpObj G] [Group.IsSolvable (ComplexPoint ⟶ G)]
    [ConnectedSpace G.left]
    (hG : IsAffineVariety G) (hV : IsAffineVariety V) (hQ : IsAffineVariety Q)
    (f : G ⟶ V) (q : G ⟶ Q) (j : Q ⟶ V) (a : G ⊗ V ⟶ V)
    [IsClosedImmersion j.left] [Smooth q.left] (hfac : q ≫ j = f) (hq : DenseRange q.left)
    (hu : ∀ {T : ComplexSchemes} (x : T ⟶ V), lift (1 : T ⟶ G) x ≫ a = x)
    (hm : ∀ {T : ComplexSchemes} (g h : T ⟶ G) (x : T ⟶ V),
      lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a)
    (hequiv : ∀ {T : ComplexSchemes} (g h : T ⟶ G),
      (g * h) ≫ f = lift g (h ≫ f) ≫ a) :
    ∃ r : Γ(Q.left, ⊤), range q.left = Q.left.basicOpen r := by
  classical
  letI : IsAffine G.left := hG.1
  letI : IsAffine V.left := hV.1
  letI : IsAffine Q.left := hQ.1
  letI : LocallyOfFiniteType G.hom := hG.2.2
  letI : LocallyOfFiniteType Q.hom := hQ.2.2
  letI : IsReduced Q.left := hQ.2.1
  letI : IsIntegral G.left := integral_of_connected_affine_group G hG
  letI : Mono j := (Over.forget _).mono_of_mono_map (f := j) (inferInstanceAs (Mono j.left))
  letI : JacobsonSpace Q.left := LocallyOfFiniteType.jacobsonSpace Q.hom
  obtain ⟨act, hact⟩ := orbit_image_points_have_action q j a f hq hfac hu hm hequiv
  letI := act
  let Y := (ComplexPoint ⟶ Q)
  let Z : Set Y := range fun g : ComplexPoint ⟶ G ↦ g ≫ q
  have hmove (g h : ComplexPoint ⟶ G) : g • (h ≫ q) = (g * h) ≫ q := by
    apply (cancel_mono j).mp
    simp only [hact, Category.assoc, hfac, hequiv]
  have hstableZ (g : ComplexPoint ⟶ G) {p : Y} (hp : p ∉ Z) : g⁻¹ • p ∉ Z := by
    rintro ⟨h, hh⟩
    apply hp
    refine ⟨g * h, ?_⟩
    change h ≫ q = g⁻¹ • p at hh
    change (g * h) ≫ q = p
    rw [← hmove, hh, smul_inv_smul]
  let B : Submodule ℂ (Y → ℂ) :=
    { carrier := {b | ∀ p ∉ Z, b p = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg p hp ↦ by simp only [Pi.add_apply, hf p hp, hg p hp, add_zero]
      smul_mem' := fun c _ hf p hp ↦ by simp only [Pi.smul_apply, hf p hp, smul_zero] }
  let A := regularPointSubmodule Q ⊓ B
  have hdecomp (b : Y → ℂ) (hb : b ∈ A) :
      ∃ (n : ℕ) (s : Fin n → Γ(G.left, ⊤)) (t : Fin n → Γ(Q.left, ⊤)),
        ∀ (g : ComplexPoint ⟶ G) (p : Y),
          b (g⁻¹ • p) = ∑ i, pointEval g (s i) * pointEval p (t i) := by
    obtain ⟨r, rfl⟩ := (Submodule.mem_inf.mp hb).1
    obtain ⟨r', hr'⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine j.left).2 r
    simpa only [pointEval_comp, hr'] using affine_action_translate_decomposition a j hact r'
  have hstableA (g : ComplexPoint ⟶ G) (b : Y → ℂ) (hb : b ∈ A) :
      functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g b ∈ A := by
    obtain ⟨n, s, t, hst⟩ := hdecomp b hb
    refine ⟨⟨∑ l, constantSection Q (pointEval g (s l)) * t l, funext fun p ↦ ?_⟩,
      fun p hp ↦ (Submodule.mem_inf.mp hb).2 (g⁻¹ • p) (hstableZ g hp)⟩
    simp only [map_sum, map_mul, pointEval_constant]
    exact (hst g p).symm
  have hfinite (b : Y → ℂ) (hb : b ∈ A) :
      ∃ (n : ℕ) (s : Fin n → Γ(G.left, ⊤)) (c : Fin n → (Y → ℂ)),
        ∀ g, functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g b = ∑ l, pointEval g (s l) • c l := by
    obtain ⟨n, s, t, hst⟩ := hdecomp b hb
    refine ⟨n, s, fun l p ↦ pointEval p (t l), fun g ↦ funext fun p ↦ ?_⟩
    change b (g⁻¹ • p) = _
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hst g p
  have hpoint (p : Y) : p.left (IsLocalRing.closedPoint ℂ) ∈ range q.left ↔ p ∈ Z :=
    point_in_range_iff hG hQ q p
  let p₀ : Y := (1 : ComplexPoint ⟶ G) ≫ q
  have hp₀ : p₀ ∈ Z := mem_range_self _
  let U : TopologicalSpace.Opens Q.left := ⟨range q.left, q.left.isOpenMap.isOpen_range⟩
  obtain ⟨_, ⟨r, rfl⟩, hr₀, hsub⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen Q.left)
      (U := U) (hpoint p₀ |>.mpr hp₀)
  let b : Y → ℂ := fun p ↦ pointEval p r
  have hbn : b ≠ 0 := by
    intro he
    exact (pointEval_ne_zero_iff p₀ r).mpr hr₀ (congrFun he p₀)
  have hb : b ∈ A := by
    refine ⟨⟨r, rfl⟩, fun p hp ↦ ?_⟩
    by_contra hn
    exact hp ((hpoint p).mp (hsub ((pointEval_ne_zero_iff p r).mp hn)))
  obtain ⟨b', hb', hn', hsemi⟩ := regular_translate_has_eigenfunction A hstableA hfinite b hb hbn
  obtain ⟨s, hs⟩ := (Submodule.mem_inf.mp hb').1
  have hbs : ∀ p : Y, b' p ≠ 0 ↔ p ∈ Z := by
    intro p
    constructor
    · intro hn
      by_contra hp
      exact hn ((Submodule.mem_inf.mp hb').2 p hp)
    · rintro ⟨g, rfl⟩
      intro hzero
      apply hn'
      funext x
      by_cases hx : x ∈ Z
      · obtain ⟨h, rfl⟩ := hx
        obtain ⟨c, hc⟩ := hsemi (h * g⁻¹)
        simpa only [hmove, inv_mul_cancel_right, hzero, mul_zero, Pi.zero_apply] using hc (g ≫ q)
      · exact (Submodule.mem_inf.mp hb').2 x hx
  refine ⟨s, ?_⟩
  have hclosed (x : Q.left) (hx : x ∈ closedPoints Q.left) :
      x ∈ range q.left ↔ x ∈ Q.left.basicOpen s := by
    let p : Y := Over.homMk _ (pointOfClosedPoint_comp Q.hom x hx)
    have he : p.left (IsLocalRing.closedPoint ℂ) = x := pointOfClosedPoint_apply _ _ _ _
    have hbne : b' p ≠ 0 ↔ pointEval p s ≠ 0 := by rw [← hs]
    have hv := (hpoint p).trans ((hbs p).symm.trans
      (hbne.trans (pointEval_ne_zero_iff p s)))
    simpa only [he] using hv
  have eq_of_open (U V : Set Q.left) (hU : IsOpen U) (hV : IsOpen V)
      (h : ∀ x ∈ closedPoints Q.left, x ∈ U → x ∈ V) : U ⊆ V := by
    intro x hx
    by_contra hnv
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (Z := U ∩ Vᶜ) ⟨x, hx, hnv⟩ (hU.isLocallyClosed.inter hV.isClosed_compl.isLocallyClosed)
    exact hy.2 (h y hyc hy.1)
  exact Subset.antisymm
    (eq_of_open _ _ q.left.isOpenMap.isOpen_range (Q.left.basicOpen s).isOpen (fun x hx ↦ (hclosed x hx).mp))
    (eq_of_open _ _ (Q.left.basicOpen s).isOpen q.left.isOpenMap.isOpen_range (fun x hx ↦ (hclosed x hx).mpr))

private theorem section_eq_zero_of_complexPoints
    {X : ComplexSchemes} [IsReduced X.left] [LocallyOfFiniteType X.hom]
    (r : Γ(X.left, ⊤)) (hr : ∀ p : ComplexPoint ⟶ X, pointEval p r = 0) : r = 0 := by
  letI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  apply eq_zero_of_basicOpen_eq_bot r
  by_contra he
  have hn : (X.left.basicOpen r : Set X.left).Nonempty :=
    by
      by_contra h
      exact he ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp h)
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hn (X.left.basicOpen r).isOpen.isLocallyClosed
  let p : ComplexPoint ⟶ X := Over.homMk _ (pointOfClosedPoint_comp X.hom z hzc)
  have hp : p.left (IsLocalRing.closedPoint ℂ) = z := pointOfClosedPoint_apply _ _ _ _
  exact (pointEval_ne_zero_iff p r).mpr (hp ▸ hz) (hr p)

private theorem constantSection_comp {X Y : ComplexSchemes} (f : X ⟶ Y) (c : ℂ) :
    f.left.appTop (constantSection Y c) = constantSection X c := by
  have h : f.left ≫ Y.hom = X.hom := f.w
  have h' := congrArg (fun g : X.left ⟶ (Spec (CommRingCat.of ℂ)) ↦
    g.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) h
  simpa only [constantSection, RingHom.comp_apply, 
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h'

set_option maxHeartbeats 800000 in
private theorem section_eq_zero_of_product_complexPoints
    {X Y : ComplexSchemes} (hX : IsAffineVariety X) (hY : IsAffineVariety Y)
    (r : Γ((X ⊗ Y).left, ⊤)) (hr : ∀ (p : ComplexPoint ⟶ X) (q : ComplexPoint ⟶ Y),
      pointEval (lift p q) r = 0) : r = 0 := by
  classical
  letI : IsAffine X.left := hX.1
  letI : IsAffine Y.left := hY.1
  letI : IsReduced X.left := hX.2.1
  letI : IsReduced Y.left := hY.2.1
  letI : LocallyOfFiniteType X.hom := hX.2.2
  letI : LocallyOfFiniteType Y.hom := hY.2.2
  letI : Algebra ℂ Γ(X.left, ⊤) := (constantSection X).toAlgebra
  obtain ⟨n, s, t, hrst⟩ := exists_finite_cross_sections X Y r
  let W := Submodule.span ℂ (range s)
  letI : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (finite_range s)
  let b := Module.finBasis ℂ W
  let u (i : Fin n) : W := ⟨s i, Submodule.subset_span (mem_range_self i)⟩
  let d (j : Fin (Module.finrank ℂ W)) := ∑ i, constantSection Y (b.repr (u i) j) * t i
  have hrbd : r = ∑ j, (fst X Y).left.appTop ((b j : W) : Γ(X.left, ⊤)) *
      (snd X Y).left.appTop (d j) := by
    have hsu (i : Fin n) : s i = ∑ j, constantSection X (b.repr (u i) j) * (b j).val := by
      have hh := congrArg Subtype.val (b.sum_repr (u i)).symm
      change s i = W.subtype (∑ j, b.repr (u i) j • b j) at hh
      rw [map_sum] at hh
      simpa only [map_smul, Submodule.subtype_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hh
    rw [hrst]
    simp_rw [hsu, d, map_sum, map_mul, constantSection_comp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdz (j : Fin (Module.finrank ℂ W)) : d j = 0 := by
    apply section_eq_zero_of_complexPoints
    intro q
    let w : W := ∑ l, pointEval q (d l) • b l
    have hw : (w : Γ(X.left, ⊤)) = 0 := by
      apply section_eq_zero_of_complexPoints
      intro p
      have hh := hr p q
      rw [hrbd] at hh
      simp only [map_sum, map_mul, ← pointEval_comp, lift_fst, lift_snd] at hh
      change pointEval p (W.subtype (∑ l, pointEval q (d l) • b l)) = 0
      simp only [map_sum, map_smul, Submodule.subtype_apply, Algebra.smul_def,
        RingHom.algebraMap_toAlgebra, map_mul, pointEval_constant]
      simpa only [mul_comm (pointEval q _)] using hh
    have hw' : w = 0 := Subtype.ext hw
    have := congrArg (fun z : W ↦ b.repr z j) hw'
    simpa only [w, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finset_sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero, Finsupp.zero_apply] using this
  simp only [hrbd, hdz, map_zero, mul_zero, Finset.sum_const_zero]

private theorem affineVariety_tensor {X Y : ComplexSchemes}
    (hX : IsAffineVariety X) (hY : IsAffineVariety Y) : IsAffineVariety (X ⊗ Y) := by
  letI : IsAffine X.left := hX.1
  letI : IsAffine Y.left := hY.1
  letI : LocallyOfFiniteType X.hom := hX.2.2
  letI : LocallyOfFiniteType Y.hom := hY.2.2
  letI : IsAffineHom X.hom := inferInstance
  letI : IsAffineHom Y.hom := inferInstance
  letI : IsAffine (X ⊗ Y).left := by change IsAffine (pullback X.hom Y.hom); infer_instance
  refine ⟨inferInstance, ?_, ?_⟩
  · letI : _root_.IsReduced Γ((X ⊗ Y).left, ⊤) := by
      rw [isReduced_iff]
      intro r hr
      apply section_eq_zero_of_product_complexPoints hX hY
      intro p q
      exact (hr.map (pointEval (lift p q))).eq_zero
    letI : IsReduced (Spec Γ((X ⊗ Y).left, ⊤)) := (affine_isReduced_iff _).mpr inferInstance
    exact isReduced_of_isOpenImmersion (X ⊗ Y).left.isoSpec.hom
  · change LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom)
    infer_instance

private noncomputable def complexAffineSpace (n : Type) : ComplexSchemes :=
  Over.mk (𝔸(n; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))

private theorem complexAffineSpace_isAffineVariety (n : Type) [Finite n] :
    IsAffineVariety (complexAffineSpace n) := by
  refine ⟨?_, ?_, ?_⟩
  · change IsAffine 𝔸(n; Spec (CommRingCat.of ℂ))
    infer_instance
  · change IsReduced 𝔸(n; Spec (CommRingCat.of ℂ))
    infer_instance
  · change LocallyOfFiniteType (𝔸(n; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
    infer_instance

private noncomputable def affineSpaceVector {n : Type} {T : ComplexSchemes}
    (r : n → Γ(T.left, ⊤)) : T ⟶ complexAffineSpace n :=
  Over.homMk (AffineSpace.homOfVector T.hom r) (AffineSpace.homOfVector_over T.hom r)

private noncomputable def affineCoord {n : Type} (i : n) :
    Γ((complexAffineSpace n).left, ⊤) :=
  AffineSpace.coord (Spec (CommRingCat.of ℂ)) i

private theorem affineSpaceVector_appTop {n : Type} {T : ComplexSchemes}
    (r : n → Γ(T.left, ⊤)) (i : n) :
    (affineSpaceVector r).left.appTop (affineCoord i) = r i :=
  AffineSpace.homOfVector_appTop_coord T.hom r i

private theorem affineSpace_hom_ext {n : Type} {T : ComplexSchemes}
    {f g : T ⟶ complexAffineSpace n}
    (h : ∀ i, f.left.appTop (affineCoord i) = g.left.appTop (affineCoord i)) : f = g := by
  apply Over.OverMorphism.ext
  exact AffineSpace.hom_ext (f.w.trans g.w.symm) h

private noncomputable def matrixAction {n : Type} [Fintype n] {G : ComplexSchemes}
    (s : n → n → Γ(G.left, ⊤)) : G ⊗ complexAffineSpace n ⟶ complexAffineSpace n :=
  affineSpaceVector fun i ↦ ∑ j,
    (fst G (complexAffineSpace n)).left.appTop (s i j) *
      (snd G (complexAffineSpace n)).left.appTop (affineCoord j)

private theorem matrixAction_appTop {n : Type} [Fintype n] {G T : ComplexSchemes}
    (s : n → n → Γ(G.left, ⊤)) (g : T ⟶ G) (x : T ⟶ complexAffineSpace n) (i : n) :
    (lift g x ≫ matrixAction s).left.appTop (affineCoord i) =
      ∑ j, g.left.appTop (s i j) * x.left.appTop (affineCoord j) := by
  change ((lift g x).left ≫ (matrixAction s).left).appTop _ = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, matrixAction, affineSpaceVector_appTop]
  simp only [map_sum, map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  change ∑ j, ((lift g x ≫ fst G _).left.appTop (s i j)) *
      ((lift g x ≫ snd G _).left.appTop (affineCoord j)) = _
  simp only [lift_fst, lift_snd]

private theorem matrixAction_laws {n : Type} [Fintype n] {G : ComplexSchemes} [GrpObj G]
    (hG : IsAffineVariety G) (s : n → n → Γ(G.left, ⊤))
    (ρ : Representation ℂ (ComplexPoint ⟶ G) (n → ℂ))
    (hs : ∀ (g : ComplexPoint ⟶ G) (v : n → ℂ) i,
      ρ g v i = ∑ j, pointEval g (s i j) * v j) :
    (∀ {T : ComplexSchemes} (x : T ⟶ complexAffineSpace n),
        lift (1 : T ⟶ G) x ≫ matrixAction s = x) ∧
    (∀ {T : ComplexSchemes} (g h : T ⟶ G) (x : T ⟶ complexAffineSpace n),
        lift (g * h) x ≫ matrixAction s = lift g (lift h x ≫ matrixAction s) ≫ matrixAction s) := by
  let V := complexAffineSpace n
  have hV : IsAffineVariety V := complexAffineSpace_isAffineVariety n
  have htest (g : ComplexPoint ⟶ G) (x : ComplexPoint ⟶ V) (i : n) :
      pointEval (lift g x ≫ matrixAction s) (affineCoord i) =
        ρ g (fun j ↦ pointEval x (affineCoord j)) i := by
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((lift g x ≫ matrixAction s).left.appTop _) = _
    rw [matrixAction_appTop, hs, map_sum]
    simp only [map_mul, pointEval, RingHom.comp_apply]
  have eunit : lift (1 : V ⟶ G) (𝟙 V) ≫ matrixAction s = 𝟙 V := by
    apply complexPoints_ext hV hV
    intro x
    apply affineSpace_hom_ext
    intro i
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1
    change pointEval (x ≫ (lift (1 : V ⟶ G) (𝟙 V) ≫ matrixAction s)) _ =
      pointEval (x ≫ 𝟙 V) _
    simpa only [comp_lift_assoc, MonObj.comp_one, Category.comp_id, map_one,
      Module.End.one_apply] using htest 1 x i
  let T := (G ⊗ G) ⊗ V
  let g : T ⟶ G := fst (G ⊗ G) V ≫ fst G G
  let h : T ⟶ G := fst (G ⊗ G) V ≫ snd G G
  let x : T ⟶ V := snd (G ⊗ G) V
  have eassoc : lift (g * h) x ≫ matrixAction s =
      lift g (lift h x ≫ matrixAction s) ≫ matrixAction s := by
    apply complexPoints_ext (affineVariety_tensor (affineVariety_tensor hG hG) hV) hV
    intro p
    apply affineSpace_hom_ext
    intro i
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1
    change pointEval (p ≫ (lift (g * h) x ≫ matrixAction s)) _ =
      pointEval (p ≫ (lift g (lift h x ≫ matrixAction s) ≫ matrixAction s)) _
    simp only [comp_lift_assoc, MonObj.comp_mul, htest, map_mul, Module.End.mul_apply]
  refine ⟨fun {U} y ↦ ?_, fun {U} a b y ↦ ?_⟩
  · have he := congrArg (fun z : V ⟶ V ↦ y ≫ z) eunit
    change y ≫ (lift (1 : V ⟶ G) (𝟙 V) ≫ matrixAction s) = y ≫ 𝟙 V at he
    rwa [comp_lift_assoc, MonObj.comp_one, Category.comp_id] at he
  · let t : U ⟶ T := lift (lift a b) y
    have ht₁ : t ≫ g = a := by
      change t ≫ (fst (G ⊗ G) V ≫ fst G G) = a
      rw [← Category.assoc]
      simp only [t, lift_fst]
    have ht₂ : t ≫ h = b := by
      change t ≫ (fst (G ⊗ G) V ≫ snd G G) = b
      rw [← Category.assoc]
      simp only [t, lift_fst, lift_snd]
    have ht₃ : t ≫ x = y := lift_snd _ _
    have he := congrArg (fun z : T ⟶ V ↦ t ≫ z) eassoc
    change t ≫ (lift (g * h) x ≫ matrixAction s) =
      t ≫ (lift g (lift h x ≫ matrixAction s) ≫ matrixAction s) at he
    simpa only [comp_lift_assoc, MonObj.comp_mul, ht₁, ht₂, ht₃] using he

private theorem finite_family_translate_subrepresentation
    {G : ComplexSchemes} [GrpObj G] {Y : Type*} [MulAction (ComplexPoint ⟶ G) Y]
    (A : Submodule ℂ (Y → ℂ))
    (hstable : ∀ g f, f ∈ A → functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g f ∈ A)
    (hfinite : ∀ f ∈ A, ∃ (n : ℕ) (r : Fin n → Γ(G.left, ⊤)) (b : Fin n → (Y → ℂ)),
      ∀ g, functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g f = ∑ i, pointEval g (r i) • b i)
    {I : Type} [Finite I] (f : I → (Y → ℂ)) (hf : ∀ i, f i ∈ A) :
    ∃ (W : Submodule ℂ (Y → ℂ)) (hW : ∀ g, W ≤ W.comap (functionTranslateRep ℂ (ComplexPoint ⟶ G) Y g)),
      (∀ i, f i ∈ W) ∧ W ≤ A ∧ Module.Finite ℂ W ∧
      ∀ (w : W) (l : W →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤),
        ∀ g, pointEval g r = l (((functionTranslateRep ℂ (ComplexPoint ⟶ G) Y).subrepresentation W hW) g w) := by
  classical
  let ρ := functionTranslateRep ℂ (ComplexPoint ⟶ G) Y
  let W := Submodule.span ℂ (range fun p : (ComplexPoint ⟶ G) × I ↦ ρ p.1 (f p.2))
  have hfW (i : I) : f i ∈ W := by
    have h : ρ 1 (f i) ∈ W := Submodule.subset_span (mem_range_self ((1 : ComplexPoint ⟶ G), i))
    rwa [map_one, Module.End.one_apply] at h
  have hW (g : ComplexPoint ⟶ G) : W ≤ W.comap (ρ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h, i⟩, rfl⟩
    change ρ g (ρ h (f i)) ∈ W
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span (mem_range_self (g * h, i))
  have hWA : W ≤ A := Submodule.span_le.mpr (by
    rintro _ ⟨⟨g, i⟩, rfl⟩
    exact hstable g (f i) (hf i))
  choose n r b hb using fun i ↦ hfinite (f i) (hf i)
  let c (p : Σ i, Fin (n i)) := b p.1 p.2
  have hWL : W ≤ Submodule.span ℂ (range c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, i⟩, rfl⟩
    change ρ g (f i) ∈ Submodule.span ℂ (range c)
    rw [show ρ g (f i) = _ from hb i g]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self (f := c) ⟨i, j⟩))
  letI : Module.Finite ℂ (Submodule.span ℂ (range c)) := Module.Finite.span_of_finite _ (finite_range c)
  letI : Module.Finite ℂ W := Module.Finite.of_injective (Submodule.inclusion hWL)
    (Submodule.inclusion_injective hWL)
  refine ⟨W, hW, hfW, hWA, inferInstance, fun w l ↦ ?_⟩
  obtain ⟨L, hL⟩ := l.exists_extend
  obtain ⟨m, s, c, hc⟩ := hfinite w (hWA w.2)
  refine ⟨∑ i, constantSection G (L (c i)) * s i, fun g ↦ ?_⟩
  have hLg : L (ρ g w) = l (((ρ.subrepresentation W hW) g w)) :=
    DFunLike.congr_fun hL ((ρ.subrepresentation W hW) g w)
  rw [← hLg, show ρ g (w : Y → ℂ) = _ from hc g, map_sum, map_sum]
  simp only [map_mul, pointEval_constant, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private noncomputable def rightInverseMultiplication (Γ : Type*) [Group Γ] : MulAction Γ Γ where
  smul g h := h * g⁻¹
  one_smul h := by change h * (1 : Γ)⁻¹ = h; rw [inv_one, mul_one]
  mul_smul g h x := by change x * (g * h)⁻¹ = x * h⁻¹ * g⁻¹; rw [mul_inv_rev, mul_assoc]

private theorem regular_right_translate_finite
    (G : ComplexSchemes) [GrpObj G] [IsAffine G.left] :
    letI := rightInverseMultiplication (ComplexPoint ⟶ G)
    ∀ (z : (ComplexPoint ⟶ G) → ℂ), z ∈ regularPointSubmodule G →
      ∃ (n : ℕ) (s : Fin n → Γ(G.left, ⊤)) (c : Fin n → ((ComplexPoint ⟶ G) → ℂ)),
        ∀ g, functionTranslateRep ℂ (ComplexPoint ⟶ G) (ComplexPoint ⟶ G) g z =
          ∑ l, pointEval g (s l) • c l := by
  intro z hz
  obtain ⟨r, rfl⟩ := hz
  obtain ⟨n, t, s, hst⟩ := exists_finite_cross_sections G G ((MonObj.mul (X := G)).left.appTop r)
  refine ⟨n, s, fun j x ↦ pointEval x (t j), fun g ↦ funext fun x ↦ ?_⟩
  change pointEval (x * (g⁻¹)⁻¹) r = _
  rw [inv_inv]
  change pointEval (lift x g ≫ MonObj.mul) r = _
  rw [pointEval_comp, hst]
  simp only [map_sum, map_mul, ← pointEval_comp, lift_fst, lift_snd,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem regular_right_translate_stable
    (G : ComplexSchemes) [GrpObj G] :
    letI := rightInverseMultiplication (ComplexPoint ⟶ G)
    ∀ (g : ComplexPoint ⟶ G) (z : (ComplexPoint ⟶ G) → ℂ), z ∈ regularPointSubmodule G →
      functionTranslateRep ℂ (ComplexPoint ⟶ G) (ComplexPoint ⟶ G) g z ∈ regularPointSubmodule G := by
  intro g z hz
  obtain ⟨r, rfl⟩ := hz
  let b := (𝟙 G) * (toUnit G ≫ g)
  refine ⟨b.left.appTop r, funext fun x ↦ ?_⟩
  have hx : x ≫ toUnit G = 𝟙 ComplexPoint := Subsingleton.elim _ _
  change pointEval x (b.left.appTop r) = pointEval (x * (g⁻¹)⁻¹) r
  rw [inv_inv, ← pointEval_comp]
  simp only [b, MonObj.comp_mul, Category.comp_id, ← Category.assoc, hx, Category.id_comp]

private noncomputable def exteriorRepresentation
    {k Γ V : Type*} [Field k] [Monoid Γ] [AddCommGroup V] [Module k V]
    (n : ℕ) (ρ : Representation k Γ V) : Representation k Γ (⋀[k]^n V) where
  toFun g := exteriorPower.map n (ρ g)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp _ _

private theorem regular_rep_of_regular_basis_coefficients
    {G : ComplexSchemes} [GrpObj G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I : Type*} [Fintype I] (b : Module.Basis I ℂ V)
    (ρ : Representation ℂ (ComplexPoint ⟶ G) V)
    (h : ∀ (i j : I), ∃ r : Γ(G.left, ⊤), ∀ g, pointEval g r = b.coord i (ρ g (b j))) :
    ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤), ∀ g, pointEval g r = l (ρ g v) := by
  classical
  choose r hr using h
  intro v l
  refine ⟨∑ j, ∑ i, constantSection G (b.repr v j * l (b i)) * r i j, fun g ↦ ?_⟩
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_mul, pointEval_constant, hr, map_smul, smul_eq_mul, ← Module.Basis.coord_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hbc : l (ρ g (b j)) = ∑ i, b.coord i (ρ g (b j)) * l (b i) := by
    have he := congrArg l (b.sum_repr (ρ g (b j)))
    simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] using he.symm
  rw [hbc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem regular_exterior_rep
    {G : ComplexSchemes} [GrpObj G] {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (n : ℕ) (ρ : Representation ℂ (ComplexPoint ⟶ G) V)
    (h : ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤), ∀ g, pointEval g r = l (ρ g v)) :
    ∀ (v : ⋀[ℂ]^n V) (l : (⋀[ℂ]^n V) →ₗ[ℂ] ℂ),
      ∃ r : Γ(G.left, ⊤), ∀ g, pointEval g r = l (exteriorRepresentation n ρ g v) := by
  classical
  let b := Module.finBasis ℂ V
  choose r hr using fun i j ↦ h (b j) (b.coord i)
  apply regular_rep_of_regular_basis_coefficients (b.exteriorPower n)
  intro i j
  let e (a : Set.powersetCard (Fin (Module.finrank ℂ V)) n) (j : Fin n) : Fin (Module.finrank ℂ V) :=
    Set.powersetCard.ofFinEmbEquiv.symm a j
  refine ⟨(Matrix.of fun a c : Fin n ↦ r (e i c) (e j a)).det, fun g ↦ ?_⟩
  rw [exteriorPower.basis_coord, exteriorPower.basis_apply]
  change _ = exteriorPower.ιMultiDual ℂ n b i
    (exteriorPower.map n (ρ g) (exteriorPower.ιMulti_family ℂ n b j))
  rw [exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti, RingHom.map_det]
  congr 1
  ext a c
  exact hr (e i c) (e j a) g

private theorem exterior_submodule_eigenline
    {k Γ V : Type*} [Field k] [Monoid Γ] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k Γ V) (W : Submodule k V) (K : Set Γ)
    (hW : ∀ g ∈ K, W ≤ W.comap (ρ g)) :
    let w := exteriorPower.ιMulti k (Module.finrank k W) (fun j ↦ (Module.finBasis k W j : V))
    w ≠ 0 ∧ ∀ g ∈ K, ∃ c : k,
      exteriorRepresentation (Module.finrank k W) ρ g w = c • w := by
  let n := Module.finrank k W
  let b := Module.finBasis k W
  let v := exteriorPower.ιMulti k n b
  have hv : v ≠ 0 := by
    intro hz
    have h := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hz
    rw [map_zero] at h
    have he : exteriorPower.alternatingMapLinearEquiv b.det v = 1 := by
      change exteriorPower.alternatingMapLinearEquiv b.det (exteriorPower.ιMulti k n b) = 1
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact b.det_self
    rw [he] at h
    exact one_ne_zero h
  let w := exteriorPower.map n W.subtype v
  have hw : w ≠ 0 := by
    intro h
    apply hv
    apply exteriorPower.map_injective_field (n := n) W.injective_subtype
    simpa only [map_zero] using h
  have hr : Module.finrank k (⋀[k]^n W) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  have he : w = exteriorPower.ιMulti k n (fun j ↦ (b j : V)) := by
    exact exteriorPower.map_apply_ιMulti W.subtype b
  change exteriorPower.ιMulti k n (fun j ↦ (b j : V)) ≠ 0 ∧ _
  rw [← he]
  refine ⟨hw, fun g hg ↦ ?_⟩
  let u : W →ₗ[k] W := (ρ g).restrict fun ⦃x⦄ hx ↦ hW g hg hx
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hr (exteriorPower.map n u v)
  refine ⟨c, ?_⟩
  have hcomp : (ρ g).comp W.subtype = W.subtype.comp u := by rfl
  change exteriorPower.map n (ρ g) (exteriorPower.map n W.subtype v) = _
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hcomp, exteriorPower.map_comp,
    LinearMap.comp_apply, ← hc, map_smul]

private theorem row_eq_zero_of_updateRow_det_eq_zero
    {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (b : I → R) (hA : IsUnit A.det)
    (hb : ∀ i, (A.updateRow i b).det = 0) : b = 0 := by
  have he : Matrix.cramer A.transpose b = 0 := funext fun i ↦
    (Matrix.cramer_transpose_apply A b i).trans (hb i)
  have h := Matrix.mulVec_cramer A.transpose b
  rw [he, Matrix.mulVec_zero, Matrix.det_transpose] at h
  exact hA.smul_left_cancel.mp (h.symm.trans (smul_zero _).symm)

private theorem complex_regular_rep_extends_character
    {G : ComplexSchemes} [GrpObj G] [Group.IsSolvable (ComplexPoint ⟶ G)]
    [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (ComplexPoint ⟶ G) V)
    (hreg : ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤),
      ∀ g, pointEval g r = l (ρ g v))
    (K : Set (ComplexPoint ⟶ G)) (χ : (ComplexPoint ⟶ G) → ℂ)
    (v : V) (hv : v ≠ 0) (hχ : ∀ a ∈ K, ρ a v = χ a • v) :
    ∃ (ψ : (ComplexPoint ⟶ G) →* ℂ) (s : Γ(G.left, ⊤)),
      (∀ a ∈ K, ψ a = χ a) ∧ ∀ g, pointEval g s = ψ g := by
  letI := complexPointTopology G
  letI := irreducible_complexPointTopology G
  obtain ⟨ψ, hψ, u, l, he⟩ := regular_solvable_rep_extends_character
    (fun a ↦ (continuous_complexPoints_word a).1)
    (fun a ↦ (continuous_complexPoints_word a).2.1)
    (fun a ↦ (continuous_complexPoints_word a).2.2.1)
    (fun a ↦ (continuous_complexPoints_word a).2.2.2)
    ρ (regular_representation_closed ρ hreg) K χ v hv hχ
  obtain ⟨s, hs⟩ := hreg u l
  exact ⟨ψ, s, hψ, fun g ↦ (hs g).trans (he g).symm⟩

private noncomputable def twistRepresentation
    {k Γ V : Type*} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
    (ρ : Representation k Γ V) (ψ : Γ →* k) : Representation k Γ V where
  toFun g := ψ g⁻¹ • ρ g
  map_one' := by rw [inv_one, map_one, one_smul, map_one]
  map_mul' g h := by rw [mul_inv_rev, map_mul, map_mul, mul_comm (ψ h⁻¹), smul_mul_smul]

private theorem regular_twist_rep
    {G : ComplexSchemes} [GrpObj G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (ComplexPoint ⟶ G) V)
    (hreg : ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤), ∀ g, pointEval g r = l (ρ g v))
    (ψ : (ComplexPoint ⟶ G) →* ℂ) (s : Γ(G.left, ⊤)) (hs : ∀ g, pointEval g s = ψ g) :
    ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤),
      ∀ g, pointEval g r = l (twistRepresentation ρ ψ g v) := by
  intro v l
  obtain ⟨r, hr⟩ := hreg v l
  refine ⟨(GrpObj.inv : G ⟶ G).left.appTop s * r, fun g ↦ ?_⟩
  rw [map_mul, ← pointEval_comp, hs, hr]
  change ψ g⁻¹ * l (ρ g v) = l (ψ g⁻¹ • ρ g v)
  rw [map_smul, smul_eq_mul]

private theorem affineVariety_ideal_fg
    {G : ComplexSchemes} (hG : IsAffineVariety G) (I : Ideal Γ(G.left, ⊤)) :
    ∃ (n : ℕ) (r : Fin n → Γ(G.left, ⊤)), Ideal.span (range r) = I := by
  classical
  letI : IsAffine G.left := hG.1
  letI : LocallyOfFiniteType G.hom := hG.2.2
  letI : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  letI : IsNoetherianRing Γ(G.left, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top G.left⟩
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, fun j ↦ (e.symm j).val, ?_⟩
  suffices (range fun j ↦ (e.symm j).val) = (s : Set Γ(G.left, ⊤)) by rwa [this]
  ext x
  exact ⟨fun ⟨j, h⟩ ↦ h ▸ (e.symm j).property, fun h ↦ ⟨e ⟨x, h⟩, by simp⟩⟩

private theorem isPullback_stabilizer_of_ker
    {G H V : ComplexSchemes} [GrpObj G] [IsAffine G.left]
    (i : H ⟶ G) [IsClosedImmersion i.left] (f : G ⟶ V)
    (hi : i ≫ f = toUnit H ≫ MonObj.one ≫ f)
    (hk : ∀ {T : ComplexSchemes} (g : T ⟶ G), g ≫ f = toUnit T ≫ MonObj.one ≫ f →
      RingHom.ker i.left.appTop.hom ≤ RingHom.ker g.left.appTop.hom) :
    IsPullback i (toUnit H) f (MonObj.one ≫ f) := by
  let liftToH (s : PullbackCone f (MonObj.one ≫ f)) : s.pt ⟶ H := by
    have hs : s.snd = toUnit s.pt := Subsingleton.elim _ _
    have hker : i.left.ker ≤ s.fst.left.ker := by
      rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine]
      exact (Scheme.IdealSheafData.equivOfIsAffine (X := G.left)).symm.toOrderIso.monotone (hk _ (hs ▸ s.condition))
    let j := IsClosedImmersion.lift i.left s.fst.left hker
    refine Over.homMk j ?_
    rw [← i.w, ← Category.assoc, IsClosedImmersion.lift_fac]
    exact s.fst.w
  have hfac (s : PullbackCone f (MonObj.one ≫ f)) : liftToH s ≫ i = s.fst := by
    apply Over.OverMorphism.ext
    exact IsClosedImmersion.lift_fac _ _ _
  letI : Mono i := (Over.forget _).mono_of_mono_map (f := i) (inferInstanceAs (Mono i.left))
  exact IsPullback.of_isLimit' ⟨hi⟩ (PullbackCone.IsLimit.mk hi liftToH hfac
    (fun s ↦ Subsingleton.elim _ _) (fun s m h₁ _ ↦ (cancel_mono i).mp (h₁.trans (hfac s).symm)))

private theorem section_eq_of_eval
    {X : ComplexSchemes} [IsReduced X.left] [LocallyOfFiniteType X.hom]
    {r s : Γ(X.left, ⊤)} (h : ∀ p : ComplexPoint ⟶ X, pointEval p r = pointEval p s) :
    r = s := by
  apply sub_eq_zero.mp
  apply section_eq_zero_of_complexPoints
  intro p
  rw [map_sub, h p, sub_self]

private theorem regular_rep_affine_orbit
    {G : ComplexSchemes} [GrpObj G] {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (hG : IsAffineVariety G) (ρ : Representation ℂ (ComplexPoint ⟶ G) U) (w : U)
    (hreg : ∀ (u : U) (l : U →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤),
      ∀ g, pointEval g r = l (ρ g u)) :
    ∃ (V : ComplexSchemes) (a : G ⊗ V ⟶ V) (v : ComplexPoint ⟶ V),
      IsAffineVariety V ∧
      (∀ {T : ComplexSchemes} (x : T ⟶ V), lift (1 : T ⟶ G) x ≫ a = x) ∧
      (∀ {T : ComplexSchemes} (g h : T ⟶ G) (x : T ⟶ V),
        lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a) ∧
      let f := lift (𝟙 G) (toUnit G ≫ v) ≫ a
      ∀ {T : ComplexSchemes} (g : T ⟶ G), (g ≫ f = toUnit T ≫ v) ↔
        ∀ (l : U →ₗ[ℂ] ℂ) (r : Γ(G.left, ⊤)),
          (∀ p, pointEval p r = l (ρ p w)) →
          g.left.appTop r = constantSection T (l w) := by
  classical
  letI : IsReduced G.left := hG.2.1
  letI : LocallyOfFiniteType G.hom := hG.2.2
  let n := Fin (Module.finrank ℂ U)
  let b : Module.Basis n ℂ U := Module.finBasis ℂ U
  let E := b.equivFun
  let σ : Representation ℂ (ComplexPoint ⟶ G) (n → ℂ) :=
    E.conjRingEquiv.toMonoidHom.comp ρ
  choose s hs using fun (i j : n) ↦ hreg (b j) (b.coord i)
  have hσ (p : ComplexPoint ⟶ G) (y : n → ℂ) (i : n) :
      σ p y i = ∑ j, pointEval p (s i j) * y j := by
    have hsum : E.symm y = ∑ j, y j • b j := b.equivFun_symm_apply y
    change b.coord i (ρ p (E.symm y)) = _
    rw [hsum]
    simp only [map_sum, map_smul, smul_eq_mul, hs]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let V := complexAffineSpace n
  let a := matrixAction s
  let v : ComplexPoint ⟶ V := affineSpaceVector (fun i ↦ constantSection ComplexPoint (b.coord i w))
  let f := lift (𝟙 G) (toUnit G ≫ v) ≫ a
  obtain ⟨hu, hm⟩ := matrixAction_laws hG s σ hσ
  refine ⟨V, a, v, complexAffineSpace_isAffineVariety n, hu, hm, ?_⟩
  have hc {T : ComplexSchemes} (i : n) :
      (toUnit T ≫ v).left.appTop (affineCoord i) = constantSection T (b.coord i w) := by
    change ((toUnit T).left ≫ v.left).appTop _ = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change (toUnit T).left.appTop ((affineSpaceVector _).left.appTop _) = _
    rw [affineSpaceVector_appTop]
    exact constantSection_comp (toUnit T) (b.coord i w)
  have hf (p : ComplexPoint ⟶ G) (i : n) :
      pointEval p (f.left.appTop (affineCoord i)) = b.coord i (ρ p w) := by
    rw [← pointEval_comp]
    change pointEval (p ≫ (lift (𝟙 G) (toUnit G ≫ v) ≫ a)) _ = _
    rw [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc]
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((lift p (toUnit ComplexPoint ≫ v) ≫ matrixAction s).left.appTop _) = _
    rw [matrixAction_appTop, map_sum]
    simp only [map_mul, hc]
    change (∑ j, pointEval p (s i j) * pointEval (𝟙 ComplexPoint)
      (constantSection ComplexPoint (b.coord j w))) = _
    simp only [pointEval_constant]
    change (∑ j, pointEval p (s i j) * E w j) = _
    rw [← hσ p (E w) i]
    change b.coord i (ρ p (E.symm (E w))) = b.coord i (ρ p w)
    rw [LinearEquiv.symm_apply_apply]
  change ∀ {T : ComplexSchemes} (g : T ⟶ G), (g ≫ f = toUnit T ≫ v) ↔ _
  intro T g
  constructor
  · intro hg l r hr
    have he : r = ∑ i, constantSection G (l (b i)) * f.left.appTop (affineCoord i) := by
      apply section_eq_of_eval
      intro p
      rw [hr p]
      simp only [map_sum, map_mul, pointEval_constant, hf]
      have hh := congrArg l (b.sum_repr (ρ p w))
      simp only [map_sum, map_smul, smul_eq_mul] at hh
      rw [← hh]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hgi (i : n) : g.left.appTop (f.left.appTop (affineCoord i)) =
        constantSection T (b.coord i w) := by
      change ((f.left.appTop ≫ g.left.appTop) (affineCoord i)) = _
      rw [← Scheme.Hom.comp_appTop]
      change (g ≫ f).left.appTop _ = _
      rw [hg, hc]
    rw [he, map_sum]
    simp only [map_mul, constantSection_comp, hgi]
    have hw : (∑ i, l (b i) * b.coord i w) = l w := by
      have hh := congrArg l (b.sum_repr w)
      simp only [map_sum, map_smul, smul_eq_mul] at hh
      rw [← hh]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    calc
      _ = ∑ i, constantSection T (l (b i) * b.coord i w) :=
        Finset.sum_congr rfl fun i _ ↦ (map_mul (constantSection T) _ _).symm
      _ = constantSection T (∑ i, l (b i) * b.coord i w) :=
        (map_sum (constantSection T) _ _).symm
      _ = _ := congrArg (constantSection T) hw
  · intro hg
    apply affineSpace_hom_ext
    intro i
    change ((g.left ≫ f.left).appTop _) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc]
    exact hg (b.coord i) _ (fun p ↦ hf p i)

private noncomputable def exteriorFunctional
    {U : Type*} [AddCommGroup U] [Module ℂ U] {n : ℕ}
    (L : Fin n → U →ₗ[ℂ] ℂ) : (⋀[ℂ]^n U) →ₗ[ℂ] ℂ :=
  exteriorPower.alternatingMapLinearEquiv ((Pi.basisFun ℂ (Fin n)).det.compLinearMap (LinearMap.pi L))

private theorem exteriorFunctional_apply
    {U : Type*} [AddCommGroup U] [Module ℂ U] {n : ℕ}
    (L : Fin n → U →ₗ[ℂ] ℂ) (x : Fin n → U) :
    exteriorFunctional L (exteriorPower.ιMulti ℂ n x) =
      (Matrix.of fun i j ↦ L i (x j)).det := by
  rw [exteriorFunctional, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply, Module.Basis.det_apply]
  rfl

set_option maxHeartbeats 800000 in
private theorem exterior_fixed_annihilates_coefficients
    {G T : ComplexSchemes} [GrpObj G] [IsReduced G.left] [LocallyOfFiniteType G.hom]
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (ρ : Representation ℂ (ComplexPoint ⟶ G) U)
    (hreg : ∀ (u : U) (l : U →ₗ[ℂ] ℂ), ∃ r : Γ(G.left, ⊤), ∀ p, pointEval p r = l (ρ p u))
    (W : Submodule ℂ U) (l : U →ₗ[ℂ] ℂ) (hl : ∀ u : W, l u = 0)
    (ψ : (ComplexPoint ⟶ G) →* ℂ) (s : Γ(G.left, ⊤)) (hs : ∀ p, pointEval p s = ψ p)
    (g : T ⟶ G)
    (hfix : let n := Module.finrank ℂ W
      let w := exteriorPower.ιMulti ℂ n (fun j ↦ (Module.finBasis ℂ W j : U))
      ∀ (L : (⋀[ℂ]^n U) →ₗ[ℂ] ℂ) (r : Γ(G.left, ⊤)),
        (∀ p, pointEval p r = L (twistRepresentation (exteriorRepresentation n ρ) ψ p w)) →
        g.left.appTop r = constantSection T (L w)) :
    ∀ (u : W) (r : Γ(G.left, ⊤)),
      (∀ p, pointEval p r = l (ρ p u)) → g.left.appTop r = 0 := by
  classical
  let n := Module.finrank ℂ W
  let b : Module.Basis (Fin n) ℂ W := Module.finBasis ℂ W
  let x (j : Fin n) : U := b j
  let w := exteriorPower.ιMulti ℂ n x
  let s' := (GrpObj.inv : G ⟶ G).left.appTop s
  have hs' (p : ComplexPoint ⟶ G) : pointEval p s' = ψ p⁻¹ := by
    rw [← pointEval_comp, hs]
    rfl
  have hdet (L : Fin n → U →ₗ[ℂ] ℂ) (C : Matrix (Fin n) (Fin n) Γ(G.left, ⊤))
      (hC : ∀ (p : ComplexPoint ⟶ G) i j, pointEval p (C i j) = L i (ρ p (x j))) :
      g.left.appTop s' * (C.map g.left.appTop.hom).det =
        constantSection T (exteriorFunctional L w) := by
    have hh := hfix (exteriorFunctional L) (s' * C.det) (fun p ↦ ?_)
    rw [map_mul, RingHom.map_det] at hh
    exact hh
    rw [map_mul, hs', RingHom.map_det]
    change _ = exteriorFunctional L (ψ p⁻¹ • (exteriorPower.map n (ρ p)) w)
    rw [map_smul, smul_eq_mul, exteriorPower.map_apply_ιMulti, exteriorFunctional_apply]
    congr 2
    ext i j
    exact hC p i j
  choose L hL using fun (i : Fin n) ↦ (b.coord i).exists_extend
  choose c hc using fun (i j : Fin n) ↦ hreg (x j) (L i)
  choose d hd using fun (j : Fin n) ↦ hreg (x j) l
  let C : Matrix (Fin n) (Fin n) Γ(G.left, ⊤) := Matrix.of c
  let A := C.map g.left.appTop.hom
  let B : Fin n → Γ(T.left, ⊤) := fun j ↦ g.left.appTop (d j)
  have hC : ∀ (p : ComplexPoint ⟶ G) i j, pointEval p (C i j) = L i (ρ p (x j)) :=
    fun p i j ↦ hc i j p
  have hI : (Matrix.of fun i j ↦ L i (x j)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    have hh := DFunLike.congr_fun (hL i) (b j)
    change L i (x j) = b.coord i (b j) at hh
    rw [Matrix.of_apply, hh, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  -- The original rows give a determinant that is a unit after pullback.
  have hunit : IsUnit (g.left.appTop s') ∧ IsUnit A.det := by
    have hh := hdet L C hC
    rw [exteriorFunctional_apply, hI, Matrix.det_one, map_one] at hh
    exact IsUnit.mul_iff.mp (hh.symm ▸ isUnit_one)
  -- Each replacement row gives a coordinate that vanishes on the fixed vector.
  have hB (i : Fin n) : (A.updateRow i B).det = 0 := by
    let L' := Function.update L i l
    have hC' (p : ComplexPoint ⟶ G) (a j : Fin n) :
        pointEval p ((C.updateRow i d) a j) = L' a (ρ p (x j)) := by
      by_cases h : a = i
      · subst a
        simpa only [Matrix.updateRow_self, L', Function.update_self] using hd j p
      · simpa only [Matrix.updateRow_ne h, L', Function.update_of_ne h] using hC p a j
    have hh := hdet L' (C.updateRow i d) hC'
    have hzero : exteriorFunctional L' w = 0 := by
      rw [exteriorFunctional_apply]
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simpa only [Matrix.of_apply, L', Function.update_self] using hl (b j)
    have hmap : (C.updateRow i d).map g.left.appTop.hom = A.updateRow i B := by
      rw [Matrix.map_updateRow]
      rfl
    rw [hmap, hzero, map_zero] at hh
    apply hunit.1.mul_left_cancel
    simpa only [mul_zero] using hh
  have hrow : B = 0 := row_eq_zero_of_updateRow_det_eq_zero A B hunit.2 hB
  intro u r hr
  have he : r = ∑ j, constantSection G (b.coord j u) * d j := by
    apply section_eq_of_eval
    intro p
    rw [hr p]
    simp only [map_sum, map_mul, pointEval_constant, hd]
    have hx : (u : U) = ∑ j, b.coord j u • x j := by
      have hv := congrArg W.subtype (b.sum_repr u)
      simpa only [map_sum, map_smul, Module.Basis.coord_apply, Submodule.subtype_apply, x] using hv.symm
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [he, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul]
  have hj : g.left.appTop (d j) = 0 := congrFun hrow j
  rw [hj, mul_zero]


set_option maxHeartbeats 900000 in
private theorem solvable_affine_group_stabilizer
    {G H : ComplexSchemes} [GrpObj G] [GrpObj H] [ConnectedSpace G.left]
    [Group.IsSolvable (ComplexPoint ⟶ G)] (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left]
    (hG : IsAffineVariety G) (hH : IsAffineVariety H) :
    ∃ (V : ComplexSchemes) (a : G ⊗ V ⟶ V) (v : ComplexPoint ⟶ V),
      IsAffineVariety V ∧
      (∀ {T : ComplexSchemes} (x : T ⟶ V), lift (1 : T ⟶ G) x ≫ a = x) ∧
      (∀ {T : ComplexSchemes} (g h : T ⟶ G) (x : T ⟶ V),
        lift (g * h) x ≫ a = lift g (lift h x ≫ a) ≫ a) ∧
      let f := lift (𝟙 G) (toUnit G ≫ v) ≫ a
      IsPullback i (toUnit H) f (MonObj.one ≫ f) := by
  classical
  letI : IsAffine G.left := hG.1
  letI : IsReduced G.left := hG.2.1
  letI : LocallyOfFiniteType G.hom := hG.2.2
  letI : IsIntegral G.left := integral_of_connected_affine_group G hG
  letI : IsReduced H.left := hH.2.1
  letI : LocallyOfFiniteType H.hom := hH.2.2
  let J := RingHom.ker i.left.appTop.hom
  obtain ⟨m, r, hr⟩ := affineVariety_ideal_fg hG J
  let Γ := (ComplexPoint ⟶ G)
  letI := rightInverseMultiplication Γ
  let z (j : Fin m) (g : Γ) := pointEval g (r j)
  obtain ⟨M, hM, hz, _, hMfin, hreg⟩ := finite_family_translate_subrepresentation
    (regularPointSubmodule G) (regular_right_translate_stable G) (regular_right_translate_finite G)
    z (fun j ↦ ⟨r j, rfl⟩)
  letI : Module.Finite ℂ M := hMfin
  let ρ := (functionTranslateRep ℂ Γ Γ).subrepresentation M hM
  have hρ (g p : Γ) (u : M) : (ρ g u : Γ → ℂ) p = (u : Γ → ℂ) (p * g) := by
    change (u : Γ → ℂ) (p * (g⁻¹)⁻¹) = _
    rw [inv_inv]
  let W : Submodule ℂ M :=
    { carrier := {u | ∀ p : ComplexPoint ⟶ H, (u : Γ → ℂ) (p ≫ i) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hf hg p ↦ by
        change _ + _ = (0 : ℂ)
        rw [hf p, hg p, add_zero]
      smul_mem' := fun c _ hu p ↦ by
        change c * _ = (0 : ℂ)
        rw [hu p, mul_zero] }
  let K : Set Γ := range fun p : ComplexPoint ⟶ H ↦ p ≫ i
  have hstable : ∀ g ∈ K, W ≤ W.comap (ρ g) := by
    rintro _ ⟨h, rfl⟩ u hu
    change ∀ p : ComplexPoint ⟶ H, (ρ (h ≫ i) u : Γ → ℂ) (p ≫ i) = 0
    intro p
    rw [hρ, ← MonObj.mul_comp]
    exact hu (p * h)
  have hrj (j : Fin m) : i.left.appTop (r j) = 0 := by
    have hj : r j ∈ J := hr ▸ Ideal.subset_span (mem_range_self j)
    exact RingHom.mem_ker.mp hj
  let u (j : Fin m) : W := ⟨⟨z j, hz j⟩, fun p ↦ by
    change pointEval (p ≫ i) (r j) = 0
    rw [pointEval_comp, hrj, map_zero]⟩
  let l : M →ₗ[ℂ] ℂ := (LinearMap.proj (1 : Γ)).comp M.subtype
  have hl (x : W) : l x = 0 := by
    have hx := x.2 (1 : ComplexPoint ⟶ H)
    rw [MonObj.one_comp] at hx
    exact hx
  have hgen (j : Fin m) (p : Γ) : pointEval p (r j) = l (ρ p (u j)) := by
    change z j p = (ρ p (u j) : Γ → ℂ) 1
    rw [hρ, one_mul]
  letI : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  letI : Module.Finite ℂ W := Module.Finite.of_injective W.subtype W.injective_subtype
  let n := Module.finrank ℂ W
  let w := exteriorPower.ιMulti ℂ n (fun j ↦ (Module.finBasis ℂ W j : M))
  have he : w ≠ 0 ∧ ∀ g ∈ K, ∃ c : ℂ, exteriorRepresentation n ρ g w = c • w :=
    exterior_submodule_eigenline ρ W K hstable
  obtain ⟨hw, heig⟩ := he
  let χ (g : Γ) : ℂ := if hg : g ∈ K then Classical.choose (heig g hg) else 1
  have hχ (g : Γ) (hg : g ∈ K) : exteriorRepresentation n ρ g w = χ g • w := by
    simpa only [χ, dif_pos hg] using Classical.choose_spec (heig g hg)
  have hregE := regular_exterior_rep n ρ hreg
  obtain ⟨ψ, s, hψ, hs⟩ :=
    complex_regular_rep_extends_character (exteriorRepresentation n ρ) hregE K χ w hw hχ
  let τ := twistRepresentation (exteriorRepresentation n ρ) ψ
  have hfixed (p : ComplexPoint ⟶ H) : τ (p ≫ i) w = w := by
    let g := p ≫ i
    have hg : g ∈ K := mem_range_self p
    change ψ g⁻¹ • (exteriorRepresentation n ρ g w) = w
    rw [hχ g hg, ← hψ g hg, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  obtain ⟨V, a, v, hV, hu, hm, hfix⟩ :=
    regular_rep_affine_orbit hG τ w (regular_twist_rep _ hregE ψ s hs)
  let f := lift (𝟙 G) (toUnit G ≫ v) ≫ a
  have hone : (MonObj.one : ComplexPoint ⟶ G) ≫ f = v := by
    have he : (MonObj.one : ComplexPoint ⟶ G) = 1 := by
      change MonObj.one = toUnit ComplexPoint ≫ MonObj.one
      rw [show toUnit ComplexPoint = 𝟙 ComplexPoint from Subsingleton.elim _ _, Category.id_comp]
    change MonObj.one ≫ (lift (𝟙 G) (toUnit G ≫ v) ≫ a) = _
    rw [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc, he]
    have hv : toUnit ComplexPoint ≫ v = v := by
      rw [show toUnit ComplexPoint = 𝟙 ComplexPoint from Subsingleton.elim _ _, Category.id_comp]
    exact (hu _).trans hv
  refine ⟨V, a, v, hV, hu, hm, ?_⟩
  change IsPullback i (toUnit H) f (MonObj.one ≫ f)
  apply isPullback_stabilizer_of_ker
  · rw [hone]
    apply (hfix i).mpr
    intro L t ht
    apply section_eq_of_eval
    intro p
    rw [← pointEval_comp, ht, hfixed, pointEval_constant]
  · intro T g hg
    have hg' : g ≫ f = toUnit T ≫ v := by
      simpa only [Category.assoc, hone] using hg
    have hd := exterior_fixed_annihilates_coefficients ρ hreg W l hl ψ s hs g ((hfix g).mp hg')
    change J ≤ _
    rw [← hr]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.mpr (hd (u j) (r j) (hgen j))

theorem OMA.solution : type_of% @OMA.S_mo_264014.main := by
  intro G H _ _ i _ hG hconn hsol hH hi
  letI : ConnectedSpace G.left := hconn
  letI : Group.IsSolvable (ComplexPoint ⟶ G) := hsol
  have hHvar := closed_subgroup_isAffineVariety i hG hH hi
  letI : IsClosedImmersion i.left := hi
  obtain ⟨V, a, v, hV, hu, hm, hfiber⟩ := solvable_affine_group_stabilizer i hG hHvar
  let f := lift (𝟙 G) (toUnit G ≫ v) ≫ a
  have hequiv {T : ComplexSchemes} (g h : T ⟶ G) :
      (g * h) ≫ f = lift g (h ≫ f) ≫ a := by
    simp only [f, comp_lift_assoc, Category.comp_id, comp_toUnit_assoc, hm]
  obtain ⟨Q, q, j, hQ, hj, hfac, hdense⟩ := affine_scheme_image f hG hV
  letI : IsClosedImmersion j.left := hj
  letI : Smooth q.left := smooth_of_affine_orbit_factor hG hQ f q j a hj hfac hdense hu hm hequiv
  obtain ⟨r, hr⟩ := affine_solvable_orbit_principal hG hV hQ f q j a hfac hdense hu hm hequiv
  exact cosetProjection_of_principal_orbit i hQ f a q j hfac hequiv hfiber r hr
