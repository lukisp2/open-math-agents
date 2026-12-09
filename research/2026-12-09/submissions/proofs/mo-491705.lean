/- Shorter-proof maintenance by lukisp2 with Codex, 2026-12-09.
Original construction: M00M00M00 and kent234535, merged PRs #232354/#227567.
Unused auxiliary results were removed; the registered theorem is unchanged. -/
import OMAStatements.S_mo_491705
import Mathlib

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Strict pullback boilerplate -/

section SP

variable {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A']
  {B : Type u₃} [Category.{v₃} B] {P : A ⥤ B} {Q : A' ⥤ B}

theorem sp_hom_ext {X Y : StrictPullback P Q} (f g : X ⟶ Y)
    (h1 : StrictPullbackHom.fst f = StrictPullbackHom.fst g)
    (h2 : StrictPullbackHom.snd f = StrictPullbackHom.snd g) : f = g := by
  obtain ⟨f1, f2, f3⟩ := f
  obtain ⟨g1, g2, g3⟩ := g
  have e1 : f1 = g1 := h1
  have e2 : f2 = g2 := h2
  subst e1; subst e2; rfl

@[simp] theorem sp_id_fst (X : StrictPullback P Q) :
    StrictPullbackHom.fst (𝟙 X) = 𝟙 X.fst := rfl

@[simp] theorem sp_id_snd (X : StrictPullback P Q) :
    StrictPullbackHom.snd (𝟙 X) = 𝟙 X.snd := rfl

@[simp] theorem sp_comp_fst {X Y Z : StrictPullback P Q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    StrictPullbackHom.fst (f ≫ g) = StrictPullbackHom.fst f ≫ StrictPullbackHom.fst g := rfl

@[simp] theorem sp_comp_snd {X Y Z : StrictPullback P Q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    StrictPullbackHom.snd (f ≫ g) = StrictPullbackHom.snd f ≫ StrictPullbackHom.snd g := rfl

@[simp] theorem sp_eqToHom_fst {X Y : StrictPullback P Q} (h : X = Y) :
    StrictPullbackHom.fst (eqToHom h) = eqToHom (congrArg StrictPullback.fst h) := by
  subst h; rfl

@[simp] theorem sp_eqToHom_snd {X Y : StrictPullback P Q} (h : X = Y) :
    StrictPullbackHom.snd (eqToHom h) = eqToHom (congrArg StrictPullback.snd h) := by
  subst h; rfl

end SP

/-! Fact boilerplate -/

section FactS

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F G : C ⥤ D} {φ : F ⟶ G}

theorem fact_hom_ext {X Y : Fact φ} (a b : X ⟶ Y)
    (h1 : FactHom.left a = FactHom.left b) (h2 : FactHom.mid a = FactHom.mid b) : a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  have e1 : a1 = b1 := h1
  have e2 : a2 = b2 := h2
  subst e1; subst e2; rfl

@[simp] theorem fact_id_left (X : Fact φ) : FactHom.left (𝟙 X) = 𝟙 X.c := rfl
@[simp] theorem fact_id_mid (X : Fact φ) : FactHom.mid (𝟙 X) = 𝟙 X.d := rfl
@[simp] theorem fact_comp_left {X Y Z : Fact φ} (a : X ⟶ Y) (b : Y ⟶ Z) :
    FactHom.left (a ≫ b) = FactHom.left a ≫ FactHom.left b := rfl
@[simp] theorem fact_comp_mid {X Y Z : Fact φ} (a : X ⟶ Y) (b : Y ⟶ Z) :
    FactHom.mid (a ≫ b) = FactHom.mid a ≫ FactHom.mid b := rfl

@[simp] theorem fact_eqToHom_left {X Y : Fact φ} (h : X = Y) :
    FactHom.left (eqToHom h) = eqToHom (congrArg Fact.c h) := by
  subst h; rfl

@[simp] theorem fact_eqToHom_mid {X Y : Fact φ} (h : X = Y) :
    FactHom.mid (eqToHom h) = eqToHom (congrArg Fact.d h) := by
  subst h; rfl

end FactS

/-! CompPair boilerplate -/

section CP

variable {D : Type u₂} [Category.{v₂} D]

theorem cp_hom_ext {X Y : CompPair D} (m n : X ⟶ Y)
    (h1 : CompPairHom.u m = CompPairHom.u n) (h2 : CompPairHom.v m = CompPairHom.v n)
    (h3 : CompPairHom.w m = CompPairHom.w n) : m = n := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := m
  obtain ⟨b1, b2, b3, b4, b5⟩ := n
  have e1 : a1 = b1 := h1
  have e2 : a2 = b2 := h2
  have e3 : a3 = b3 := h3
  subst e1; subst e2; subst e3; rfl

@[simp] theorem cp_id_u (X : CompPair D) : CompPairHom.u (𝟙 X) = 𝟙 X.a := rfl
@[simp] theorem cp_id_v (X : CompPair D) : CompPairHom.v (𝟙 X) = 𝟙 X.b := rfl
@[simp] theorem cp_id_w (X : CompPair D) : CompPairHom.w (𝟙 X) = 𝟙 X.c := rfl
@[simp] theorem cp_comp_u {X Y Z : CompPair D} (m : X ⟶ Y) (n : Y ⟶ Z) :
    CompPairHom.u (m ≫ n) = CompPairHom.u m ≫ CompPairHom.u n := rfl
@[simp] theorem cp_comp_v {X Y Z : CompPair D} (m : X ⟶ Y) (n : Y ⟶ Z) :
    CompPairHom.v (m ≫ n) = CompPairHom.v m ≫ CompPairHom.v n := rfl
@[simp] theorem cp_comp_w {X Y Z : CompPair D} (m : X ⟶ Y) (n : Y ⟶ Z) :
    CompPairHom.w (m ≫ n) = CompPairHom.w m ≫ CompPairHom.w n := rfl

@[simp] theorem cp_eqToHom_u {X Y : CompPair D} (h : X = Y) :
    CompPairHom.u (eqToHom h) = eqToHom (congrArg CompPair.a h) := by
  subst h; rfl
@[simp] theorem cp_eqToHom_v {X Y : CompPair D} (h : X = Y) :
    CompPairHom.v (eqToHom h) = eqToHom (congrArg CompPair.b h) := by
  subst h; rfl
@[simp] theorem cp_eqToHom_w {X Y : CompPair D} (h : X = Y) :
    CompPairHom.w (eqToHom h) = eqToHom (congrArg CompPair.c h) := by
  subst h; rfl

theorem init_uniq {x y : D} (h : IsInitialObj x) (a b : x ⟶ y) : a = b := by
  obtain ⟨f, hf⟩ := h y
  rw [hf a, hf b]

theorem term_uniq {x y : D} (h : IsTerminalObj x) (a b : y ⟶ x) : a = b := by
  obtain ⟨f, hf⟩ := h y
  rw [hf a, hf b]

end CP

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! PiObj boilerplate -/

section PiS

variable {P : Type u} {C : P → Type u₁} [∀ p, Category.{v₁} (C p)]

theorem pi_hom_ext {X Y : PiObj C} (a b : X ⟶ Y)
    (h : ∀ p, PiHom.app a p = PiHom.app b p) : a = b := by
  obtain ⟨a1⟩ := a
  obtain ⟨b1⟩ := b
  have e : a1 = b1 := funext h
  subst e; rfl

@[simp] theorem pi_id_app (X : PiObj C) (p : P) : PiHom.app (𝟙 X) p = 𝟙 (X.val p) := rfl
@[simp] theorem pi_comp_app {X Y Z : PiObj C} (a : X ⟶ Y) (b : Y ⟶ Z) (p : P) :
    PiHom.app (a ≫ b) p = PiHom.app a p ≫ PiHom.app b p := rfl
@[simp] theorem pi_eqToHom_app {X Y : PiObj C} (h : X = Y) (p : P) :
    PiHom.app (eqToHom h) p = eqToHom (congrFun (congrArg PiObj.val h) p) := by
  subst h; rfl

end PiS

section PosetS

variable {P : Type u} [PartialOrder P] {S : PosetNatSystem.{u, u₁, v₁} P}

/-! PosetBiLaxLim boilerplate -/

theorem bi_hom_ext {X Y : PosetBiLaxLim S} (a b : X ⟶ Y)
    (h : ∀ p, PosetBiLaxLimHom.comp a p = PosetBiLaxLimHom.comp b p) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have e : a1 = b1 := funext h
  subst e; rfl

@[simp] theorem bi_id_comp (X : PosetBiLaxLim S) (p : P) :
    PosetBiLaxLimHom.comp (𝟙 X) p = 𝟙 (X.obj p) := rfl
@[simp] theorem bi_comp_comp {X Y Z : PosetBiLaxLim S} (a : X ⟶ Y) (b : Y ⟶ Z) (p : P) :
    PosetBiLaxLimHom.comp (a ≫ b) p = PosetBiLaxLimHom.comp a p ≫ PosetBiLaxLimHom.comp b p := rfl
@[simp] theorem bi_eqToHom_comp {X Y : PosetBiLaxLim S} (h : X = Y) (p : P) :
    PosetBiLaxLimHom.comp (eqToHom h) p = eqToHom (congrFun (congrArg PosetBiLaxLim.obj h) p) := by
  subst h; rfl

theorem left_hom_ext {X Y : PosetLeftLaxLim S} (a b : X ⟶ Y)
    (h : ∀ p, PosetLeftLaxLimHom.comp a p = PosetLeftLaxLimHom.comp b p) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have e : a1 = b1 := funext h
  subst e; rfl

@[simp] theorem left_id_comp (X : PosetLeftLaxLim S) (p : P) :
    PosetLeftLaxLimHom.comp (𝟙 X) p = 𝟙 (X.obj p) := rfl
@[simp] theorem left_comp_comp {X Y Z : PosetLeftLaxLim S} (a : X ⟶ Y) (b : Y ⟶ Z) (p : P) :
    PosetLeftLaxLimHom.comp (a ≫ b) p =
      PosetLeftLaxLimHom.comp a p ≫ PosetLeftLaxLimHom.comp b p := rfl
@[simp] theorem left_eqToHom_comp {X Y : PosetLeftLaxLim S} (h : X = Y) (p : P) :
    PosetLeftLaxLimHom.comp (eqToHom h) p =
      eqToHom (congrFun (congrArg PosetLeftLaxLim.obj h) p) := by
  subst h; rfl

theorem right_hom_ext {X Y : PosetRightLaxLim S} (a b : X ⟶ Y)
    (h : ∀ p, PosetRightLaxLimHom.comp a p = PosetRightLaxLimHom.comp b p) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have e : a1 = b1 := funext h
  subst e; rfl

@[simp] theorem right_id_comp (X : PosetRightLaxLim S) (p : P) :
    PosetRightLaxLimHom.comp (𝟙 X) p = 𝟙 (X.obj p) := rfl
@[simp] theorem right_comp_comp {X Y Z : PosetRightLaxLim S} (a : X ⟶ Y) (b : Y ⟶ Z) (p : P) :
    PosetRightLaxLimHom.comp (a ≫ b) p =
      PosetRightLaxLimHom.comp a p ≫ PosetRightLaxLimHom.comp b p := rfl
@[simp] theorem right_eqToHom_comp {X Y : PosetRightLaxLim S} (h : X = Y) (p : P) :
    PosetRightLaxLimHom.comp (eqToHom h) p =
      eqToHom (congrFun (congrArg PosetRightLaxLim.obj h) p) := by
  subst h; rfl

theorem diag_hom_ext {X Y : PosetDiagCone S} (a b : X ⟶ Y)
    (h1 : ∀ p, PosetDiagConeHom.compL a p = PosetDiagConeHom.compL b p)
    (h2 : ∀ p, PosetDiagConeHom.compR a p = PosetDiagConeHom.compR b p) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have e1 : a1 = b1 := funext h1
  have e2 : a2 = b2 := funext h2
  subst e1; subst e2; rfl

@[simp] theorem diag_id_compL (X : PosetDiagCone S) (p : P) :
    PosetDiagConeHom.compL (𝟙 X) p = 𝟙 (X.objL p) := rfl
@[simp] theorem diag_id_compR (X : PosetDiagCone S) (p : P) :
    PosetDiagConeHom.compR (𝟙 X) p = 𝟙 (X.objR p) := rfl
@[simp] theorem diag_comp_compL {X Y Z : PosetDiagCone S} (a : X ⟶ Y) (b : Y ⟶ Z) (p : P) :
    PosetDiagConeHom.compL (a ≫ b) p =
      PosetDiagConeHom.compL a p ≫ PosetDiagConeHom.compL b p := rfl
@[simp] theorem diag_comp_compR {X Y Z : PosetDiagCone S} (a : X ⟶ Y) (b : Y ⟶ Z) (p : P) :
    PosetDiagConeHom.compR (a ≫ b) p =
      PosetDiagConeHom.compR a p ≫ PosetDiagConeHom.compR b p := rfl
@[simp] theorem diag_eqToHom_compL {X Y : PosetDiagCone S} (h : X = Y) (p : P) :
    PosetDiagConeHom.compL (eqToHom h) p =
      eqToHom (congrFun (congrArg PosetDiagCone.objL h) p) := by
  subst h; rfl
@[simp] theorem diag_eqToHom_compR {X Y : PosetDiagCone S} (h : X = Y) (p : P) :
    PosetDiagConeHom.compR (eqToHom h) p =
      eqToHom (congrFun (congrArg PosetDiagCone.objR h) p) := by
  subst h; rfl

end PosetS

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Generic lemmas: equalities that are reflexive up to unfolding, and the
fully faithful + surjective on objects criterion -/

section Gen

variable {K : Type u₁} [Category.{v₁} K]

theorem conj_of_eq {a b : K} (f g : a ⟶ b) (hfg : f = g) (h1 : b = b) (h2 : a = a) :
    f ≫ eqToHom h1 = eqToHom h2 ≫ g := by
  subst hfg; simp

theorem conj_refl_eq {a b : K} (f g : a ⟶ b) (h1 : b = b) (h2 : a = a)
    (e : f ≫ eqToHom h1 = eqToHom h2 ≫ g) : f = g := by
  simpa using e

theorem mid_refl {a b c : K} (f : a ⟶ b) (g : b ⟶ c) (h : b = b) :
    f ≫ eqToHom h ≫ g = f ≫ g := by
  simp

theorem nonempty_equiv_of {L : Type u₂} [Category.{v₂} L] (Φ : K ⥤ L)
    (hinj : ∀ {X Y : K} (a b : X ⟶ Y), Φ.map a = Φ.map b → a = b)
    (hsurj : ∀ {X Y : K} (h : Φ.obj X ⟶ Φ.obj Y), ∃ a : X ⟶ Y, Φ.map a = h)
    (hess : ∀ Z : L, ∃ X : K, Φ.obj X = Z) : Nonempty (K ≌ L) := by
  have h1 : Φ.Faithful := ⟨by intro X Y a b h; exact hinj a b h⟩
  have h2 : Φ.Full := ⟨by intro X Y h; exact hsurj h⟩
  have h3 : Φ.EssSurj := ⟨by
    intro Z
    obtain ⟨X, hX⟩ := hess Z
    exact ⟨X, ⟨eqToIso hX⟩⟩⟩
  have h4 : Φ.IsEquivalence := { faithful := h1, full := h2, essSurj := h3 }
  exact ⟨Φ.asEquivalence⟩

end Gen

/-! Comma objects with fixed left and right components -/

section CommaG

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] {L : A ⥤ T} {R : B ⥤ T}

theorem comma_mk_congr {l : A} {r : B} {p q : L.obj l ⟶ R.obj r} (e : p = q) :
    (⟨l, r, p⟩ : Comma L R) = ⟨l, r, q⟩ := by
  subst e; rfl

theorem comma_mk_inj {l : A} {r : B} {p q : L.obj l ⟶ R.obj r}
    (h : (⟨l, r, p⟩ : Comma L R) = ⟨l, r, q⟩) : p = q := by
  cases h; rfl

theorem comma_sq_of_eq {l l' : A} {r r' : B} {p q : L.obj l ⟶ R.obj r}
    {p' q' : L.obj l' ⟶ R.obj r'}
    (h : (⟨l, r, p⟩ : Comma L R) = ⟨l, r, q⟩) (h' : (⟨l', r', p'⟩ : Comma L R) = ⟨l', r', q'⟩)
    (s : (⟨l, r, p⟩ : Comma L R) ⟶ ⟨l', r', p'⟩) (t : (⟨l, r, q⟩ : Comma L R) ⟶ ⟨l', r', q'⟩)
    (el : s.left = t.left) (er : s.right = t.right) :
    s ≫ eqToHom h' = eqToHom h ≫ t := by
  cases h; cases h'
  have e : s = t := Comma.hom_ext _ _ el er
  subst e; simp

theorem comma_sq_eq {l l' : A} {r r' : B} {p q : L.obj l ⟶ R.obj r}
    {p' q' : L.obj l' ⟶ R.obj r'}
    (h : (⟨l, r, p⟩ : Comma L R) = ⟨l, r, q⟩) (h' : (⟨l', r', p'⟩ : Comma L R) = ⟨l', r', q'⟩)
    (s : (⟨l, r, p⟩ : Comma L R) ⟶ ⟨l', r', p'⟩) (t : (⟨l, r, q⟩ : Comma L R) ⟶ ⟨l', r', q'⟩)
    (e : s ≫ eqToHom h' = eqToHom h ≫ t) :
    s.left = t.left ∧ s.right = t.right := by
  cases h; cases h'
  have e' : s = t := by simpa using e
  subst e'; exact ⟨rfl, rfl⟩

end CommaG

/-! Diagonal cones with fixed object components -/

section DiagG

variable {P : Type u} [PartialOrder P] {S : PosetNatSystem.{u, u₁, v₁} P}

theorem diag_mk_congr {oL oR : ∀ p : P, S.C p}
    {a b : ∀ {p q : P} (h : p < q), (S.F h).obj (oL p) ⟶ (S.G h).obj (oR p)}
    (e : ∀ {p q : P} (h : p < q), a h = b h) :
    (⟨oL, oR, @a⟩ : PosetDiagCone S) = ⟨oL, oR, @b⟩ := by
  have e' : @a = @b := by
    funext p q h
    exact e h
  subst e'; rfl

theorem diag_mk_inj {oL oR : ∀ p : P, S.C p}
    {a b : ∀ {p q : P} (h : p < q), (S.F h).obj (oL p) ⟶ (S.G h).obj (oR p)}
    (h : (⟨oL, oR, @a⟩ : PosetDiagCone S) = ⟨oL, oR, @b⟩) {p q : P} (hpq : p < q) :
    a hpq = b hpq := by
  cases h; rfl

theorem diag_sq_of_eq {oL oR oL' oR' : ∀ p : P, S.C p}
    {a b : ∀ {p q : P} (h : p < q), (S.F h).obj (oL p) ⟶ (S.G h).obj (oR p)}
    {a' b' : ∀ {p q : P} (h : p < q), (S.F h).obj (oL' p) ⟶ (S.G h).obj (oR' p)}
    (h : (⟨oL, oR, @a⟩ : PosetDiagCone S) = ⟨oL, oR, @b⟩)
    (h' : (⟨oL', oR', @a'⟩ : PosetDiagCone S) = ⟨oL', oR', @b'⟩)
    (s : (⟨oL, oR, @a⟩ : PosetDiagCone S) ⟶ ⟨oL', oR', @a'⟩)
    (t : (⟨oL, oR, @b⟩ : PosetDiagCone S) ⟶ ⟨oL', oR', @b'⟩)
    (el : ∀ p, PosetDiagConeHom.compL s p = PosetDiagConeHom.compL t p)
    (er : ∀ p, PosetDiagConeHom.compR s p = PosetDiagConeHom.compR t p) :
    s ≫ eqToHom h' = eqToHom h ≫ t := by
  cases h; cases h'
  have e : s = t := diag_hom_ext _ _ el er
  subst e; simp

theorem diag_sq_eq {oL oR oL' oR' : ∀ p : P, S.C p}
    {a b : ∀ {p q : P} (h : p < q), (S.F h).obj (oL p) ⟶ (S.G h).obj (oR p)}
    {a' b' : ∀ {p q : P} (h : p < q), (S.F h).obj (oL' p) ⟶ (S.G h).obj (oR' p)}
    (h : (⟨oL, oR, @a⟩ : PosetDiagCone S) = ⟨oL, oR, @b⟩)
    (h' : (⟨oL', oR', @a'⟩ : PosetDiagCone S) = ⟨oL', oR', @b'⟩)
    (s : (⟨oL, oR, @a⟩ : PosetDiagCone S) ⟶ ⟨oL', oR', @a'⟩)
    (t : (⟨oL, oR, @b⟩ : PosetDiagCone S) ⟶ ⟨oL', oR', @b'⟩)
    (e : s ≫ eqToHom h' = eqToHom h ≫ t) :
    (∀ p, PosetDiagConeHom.compL s p = PosetDiagConeHom.compL t p) ∧
      (∀ p, PosetDiagConeHom.compR s p = PosetDiagConeHom.compR t p) := by
  cases h; cases h'
  have e' : s = t := by simpa using e
  subst e'; exact ⟨fun _ => rfl, fun _ => rfl⟩

end DiagG

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 4: initial / terminal collapse -/

section Collapse

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}

def initFun (φ : F ⟶ G) : Fact φ ⥤ Comma (𝟭 D) G where
  obj X := { left := X.d, right := X.c, hom := X.g }
  map m := { left := FactHom.mid m, right := FactHom.left m, w := FactHom.wR m }
  map_id _ := rfl
  map_comp _ _ := rfl

def termFun (φ : F ⟶ G) : Fact φ ⥤ Comma F (𝟭 D) where
  obj X := { left := X.c, right := X.d, hom := X.f }
  map m := { left := FactHom.left m, right := FactHom.mid m, w := FactHom.wL m }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem clause4init (φ : F ⟶ G) (hF : ∀ c : C, IsInitialObj (F.obj c)) :
    Nonempty (Fact φ ≌ Comma (𝟭 D) G) := by
  apply nonempty_equiv_of (initFun φ)
  · intro X Y a b h
    apply fact_hom_ext
    · exact congrArg CommaMorphism.right h
    · exact congrArg CommaMorphism.left h
  · intro X Y h
    refine ⟨{ left := CommaMorphism.right h, mid := CommaMorphism.left h,
              wL := init_uniq (hF X.c) _ _, wR := CommaMorphism.w h }, ?_⟩
    exact Comma.hom_ext _ _ rfl rfl
  · intro Z
    exact ⟨{ c := Z.right, d := Z.left, f := Classical.choose (hF Z.right Z.left), g := Z.hom,
             fac := init_uniq (hF Z.right) _ _ }, rfl⟩

theorem clause4term (φ : F ⟶ G) (hG : ∀ c : C, IsTerminalObj (G.obj c)) :
    Nonempty (Fact φ ≌ Comma F (𝟭 D)) := by
  apply nonempty_equiv_of (termFun φ)
  · intro X Y a b h
    apply fact_hom_ext
    · exact congrArg CommaMorphism.left h
    · exact congrArg CommaMorphism.right h
  · intro X Y h
    refine ⟨{ left := CommaMorphism.left h, mid := CommaMorphism.right h,
              wL := CommaMorphism.w h, wR := term_uniq (hG Y.c) _ _ }, ?_⟩
    exact Comma.hom_ext _ _ rfl rfl
  · intro Z
    exact ⟨{ c := Z.left, d := Z.right, f := Z.hom, g := Classical.choose (hG Z.left Z.right),
             fac := term_uniq (hG Z.left) _ _ }, rfl⟩

theorem clause4 (φ : F ⟶ G) :
    ((∀ c : C, IsInitialObj (F.obj c)) → Nonempty (Fact φ ≌ Comma (𝟭 D) G)) ∧
    ((∀ c : C, IsTerminalObj (G.obj c)) → Nonempty (Fact φ ≌ Comma F (𝟭 D))) :=
  ⟨fun hF => clause4init φ hF, fun hG => clause4term φ hG⟩

end Collapse

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 2: functors into Fact are bi-lax cones -/

section Cone

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F G : C ⥤ D}

def factProjC (φ : F ⟶ G) : Fact φ ⥤ C where
  obj X := X.c
  map m := FactHom.left m
  map_id _ := rfl
  map_comp _ _ := rfl

def factProjD (φ : F ⟶ G) : Fact φ ⥤ D where
  obj X := X.d
  map m := FactHom.mid m
  map_id _ := rfl
  map_comp _ _ := rfl

def coneOfFunctor (φ : F ⟶ G) (H : E ⥤ Fact φ) : BiLaxCone E φ where
  projC := H ⋙ factProjC φ
  projD := H ⋙ factProjD φ
  leftNat :=
    { app := fun e => (H.obj e).f
      naturality := fun _ _ u => FactHom.wL (H.map u) }
  rightNat :=
    { app := fun e => (H.obj e).g
      naturality := fun _ _ u => FactHom.wR (H.map u) }
  fac := by
    ext e
    exact (H.obj e).fac

def functorOfCone (φ : F ⟶ G) (K : BiLaxCone E φ) : E ⥤ Fact φ where
  obj e :=
    { c := K.projC.obj e
      d := K.projD.obj e
      f := K.leftNat.app e
      g := K.rightNat.app e
      fac := congrArg (fun t => t.app e) K.fac }
  map u :=
    { left := K.projC.map u
      mid := K.projD.map u
      wL := K.leftNat.naturality u
      wR := K.rightNat.naturality u }
  map_id e := by
    apply fact_hom_ext
    · exact K.projC.map_id e
    · exact K.projD.map_id e
  map_comp u w := by
    apply fact_hom_ext
    · exact K.projC.map_comp u w
    · exact K.projD.map_comp u w

def coneEquiv (φ : F ⟶ G) : (E ⥤ Fact φ) ≃ BiLaxCone E φ where
  toFun := coneOfFunctor φ
  invFun := functorOfCone φ
  left_inv _ := rfl
  right_inv _ := rfl

theorem clause2 (φ : F ⟶ G) : Nonempty ((E ⥤ Fact φ) ≃ BiLaxCone E φ) :=
  ⟨coneEquiv φ⟩

end Cone

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 3: the bare fiber product is not equivalent to Fact

Example: `C` the one-object discrete category, `D` the one-object category of the multiplicative
monoid of natural numbers, `F = G` the constant functor, `φ = 𝟙`.  Then `Fact φ` is thin (all parallel
morphisms are equal), while the bare fiber product has an object with two distinct endomorphisms. -/

section Counter

abbrev cF : Discrete PUnit.{1} ⥤ SingleObj ℕ :=
  (Functor.const (Discrete PUnit.{1})).obj (SingleObj.star ℕ)

def homNat {x y : SingleObj ℕ} (m : x ⟶ y) : ℕ := m

theorem counter_thin (X Y : Fact (𝟙 cF)) (a b : X ⟶ Y) : a = b := by
  apply fact_hom_ext
  · exact Subsingleton.elim _ _
  · have hX : homNat X.g * homNat X.f = 1 := X.fac
    have hXf : homNat X.f = 1 := Nat.dvd_one.mp (Dvd.intro_left _ hX)
    have ha : homNat (FactHom.mid a) * homNat X.f = homNat Y.f * 1 := (FactHom.wL a).symm
    have hb : homNat (FactHom.mid b) * homNat X.f = homNat Y.f * 1 := (FactHom.wL b).symm
    rw [hXf] at ha hb
    have hab : homNat (FactHom.mid a) = homNat (FactHom.mid b) := by omega
    exact hab

def cX0 : BareCommaFiberProd cF cF where
  fst := { left := ⟨PUnit.unit⟩, right := SingleObj.star ℕ, hom := (0 : ℕ) }
  snd := { left := SingleObj.star ℕ, right := ⟨PUnit.unit⟩, hom := (0 : ℕ) }
  eq_obj := rfl

def cEnd : cX0 ⟶ cX0 where
  fst := { left := 𝟙 _, right := (0 : ℕ), w := rfl }
  snd := { left := (0 : ℕ), right := 𝟙 _, w := rfl }
  eq_hom := rfl

theorem cEnd_ne : cEnd ≠ 𝟙 cX0 := by
  intro h
  have h3 : (0 : ℕ) = 1 :=
    congrArg (fun m : cX0 ⟶ cX0 => (CommaMorphism.right (StrictPullbackHom.fst m) : ℕ)) h
  exact absurd h3 (by decide)

theorem clause3 : ∃ (C : Type) (_ : Category.{0} C) (D : Type) (_ : Category.{0} D)
    (F G : C ⥤ D) (φ : F ⟶ G), ¬ Nonempty (Fact φ ≌ BareCommaFiberProd F G) := by
  refine ⟨Discrete PUnit.{1}, inferInstance, SingleObj ℕ, inferInstance, cF, cF, 𝟙 cF, ?_⟩
  rintro ⟨e⟩
  have h : e.inverse.map cEnd = e.inverse.map (𝟙 cX0) := counter_thin _ _ _ _
  exact cEnd_ne (e.inverse.map_injective h)

end Counter

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 1, second half: `Fact φ ≌ ArrowPullback φ` -/

section ArrowS

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}

def arrowFun (φ : F ⟶ G) : Fact φ ⥤ ArrowPullback φ where
  obj X :=
    { fst := { a := F.obj X.c, b := X.d, c := G.obj X.c, f := X.f, g := X.g }
      snd := X.c
      eq_obj := congrArg Arrow.mk X.fac }
  map {X Y} m :=
    { fst :=
        { u := F.map (FactHom.left m)
          v := FactHom.mid m
          w := G.map (FactHom.left m)
          sqL := FactHom.wL m
          sqR := FactHom.wR m }
      snd := FactHom.left m
      eq_hom := comma_sq_of_eq (congrArg Arrow.mk X.fac) (congrArg Arrow.mk Y.fac) _ _ rfl rfl }
  map_id X := sp_hom_ext _ _ (cp_hom_ext _ _ (F.map_id _) rfl (G.map_id _)) rfl
  map_comp a b := sp_hom_ext _ _ (cp_hom_ext _ _ (F.map_comp _ _) rfl (G.map_comp _ _)) rfl

theorem clause1b (φ : F ⟶ G) : Nonempty (Fact φ ≌ ArrowPullback φ) := by
  apply nonempty_equiv_of (arrowFun φ)
  · intro X Y a b h
    apply fact_hom_ext
    · exact congrArg StrictPullbackHom.snd h
    · exact congrArg (fun m : (arrowFun φ).obj X ⟶ (arrowFun φ).obj Y =>
        CompPairHom.v (StrictPullbackHom.fst m)) h
  · intro X Y h
    obtain ⟨hu, hw⟩ := comma_sq_eq (congrArg Arrow.mk X.fac) (congrArg Arrow.mk Y.fac) _ _
      (StrictPullbackHom.eq_hom h)
    have hu' : CompPairHom.u (StrictPullbackHom.fst h) = F.map (StrictPullbackHom.snd h) := hu
    have hw' : CompPairHom.w (StrictPullbackHom.fst h) = G.map (StrictPullbackHom.snd h) := hw
    refine ⟨{ left := StrictPullbackHom.snd h, mid := CompPairHom.v (StrictPullbackHom.fst h),
              wL := ?_, wR := ?_ }, ?_⟩
    · exact (congrArg (fun t => t ≫ Y.f) hu'.symm).trans
        (CompPairHom.sqL (StrictPullbackHom.fst h))
    · exact (CompPairHom.sqR (StrictPullbackHom.fst h)).trans
        (congrArg (fun t => X.g ≫ t) hw')
    · apply sp_hom_ext
      · apply cp_hom_ext
        · exact hu'.symm
        · rfl
        · exact hw'.symm
      · rfl
  · intro Z
    obtain ⟨⟨a, b, c, f, g⟩, s, e⟩ := Z
    have ha0 := congrArg Comma.left e
    have hc0 := congrArg Comma.right e
    have ha : a = F.obj s := ha0
    have hc : c = G.obj s := hc0
    subst ha; subst hc
    have hfg0 := comma_mk_inj e
    have hfg : f ≫ g = φ.app s := hfg0
    exact ⟨{ c := s, d := b, f := f, g := g, fac := hfg }, rfl⟩

end ArrowS

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 1, first half: `Fact φ ≌ CommaPullback φ` -/

section CommaS

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}

theorem commaFun_eq (φ : F ⟶ G) (X : Fact φ) (h : X.d = X.d) :
    (⟨X.c, X.c, X.f ≫ eqToHom h ≫ X.g⟩ : Comma F G) = ⟨X.c, X.c, φ.app X.c⟩ :=
  comma_mk_congr ((mid_refl X.f X.g h).trans X.fac)

def commaFun (φ : F ⟶ G) : Fact φ ⥤ CommaPullback φ where
  obj X :=
    { fst :=
        { fst := { left := X.c, right := X.d, hom := X.f }
          snd := { left := X.d, right := X.c, hom := X.g }
          eq_obj := rfl }
      snd := X.c
      eq_obj := commaFun_eq φ X rfl }
  map {X Y} m :=
    { fst :=
        { fst := { left := FactHom.left m, right := FactHom.mid m, w := FactHom.wL m }
          snd := { left := FactHom.mid m, right := FactHom.left m, w := FactHom.wR m }
          eq_hom := conj_of_eq _ _ rfl _ _ }
      snd := FactHom.left m
      eq_hom := comma_sq_of_eq (commaFun_eq φ X rfl) (commaFun_eq φ Y rfl) _ _ rfl rfl }
  map_id _ := sp_hom_ext _ _ (sp_hom_ext _ _ rfl rfl) rfl
  map_comp _ _ := sp_hom_ext _ _ (sp_hom_ext _ _ rfl rfl) rfl

theorem clause1a (φ : F ⟶ G) : Nonempty (Fact φ ≌ CommaPullback φ) := by
  apply nonempty_equiv_of (commaFun φ)
  · intro X Y a b h
    apply fact_hom_ext
    · exact congrArg StrictPullbackHom.snd h
    · exact congrArg (fun m : (commaFun φ).obj X ⟶ (commaFun φ).obj Y =>
        CommaMorphism.right (StrictPullbackHom.fst (StrictPullbackHom.fst m))) h
  · intro X Y h
    have e1 : (commaLeftProj F).map (StrictPullbackHom.fst (StrictPullbackHom.fst h)) =
        (commaRightProj G).map (StrictPullbackHom.snd (StrictPullbackHom.fst h)) :=
      conj_refl_eq _ _ _ _ (StrictPullbackHom.eq_hom (StrictPullbackHom.fst h))
    have e1l : CommaMorphism.left (StrictPullbackHom.fst (StrictPullbackHom.fst h)) =
        CommaMorphism.right (StrictPullbackHom.snd (StrictPullbackHom.fst h)) :=
      congrArg Prod.fst e1
    have e1r : CommaMorphism.right (StrictPullbackHom.fst (StrictPullbackHom.fst h)) =
        CommaMorphism.left (StrictPullbackHom.snd (StrictPullbackHom.fst h)) :=
      congrArg Prod.snd e1
    obtain ⟨h2l, h2r⟩ := comma_sq_eq (commaFun_eq φ X rfl) (commaFun_eq φ Y rfl) _ _
      (StrictPullbackHom.eq_hom h)
    have hs : CommaMorphism.left (StrictPullbackHom.fst (StrictPullbackHom.fst h)) =
        StrictPullbackHom.snd h := h2l
    have hs2 : CommaMorphism.right (StrictPullbackHom.snd (StrictPullbackHom.fst h)) =
        StrictPullbackHom.snd h := h2r
    refine ⟨{ left := StrictPullbackHom.snd h
              mid := CommaMorphism.right (StrictPullbackHom.fst (StrictPullbackHom.fst h))
              wL := ?_, wR := ?_ }, ?_⟩
    · exact (congrArg (fun t => F.map t ≫ Y.f) hs.symm).trans
        (CommaMorphism.w (StrictPullbackHom.fst (StrictPullbackHom.fst h)))
    · exact (congrArg (fun t => t ≫ Y.g) e1r).trans
        ((CommaMorphism.w (StrictPullbackHom.snd (StrictPullbackHom.fst h))).trans
          (congrArg (fun t => X.g ≫ G.map t) hs2))
    · apply sp_hom_ext
      · apply sp_hom_ext
        · exact Comma.hom_ext _ _ hs.symm rfl
        · exact Comma.hom_ext _ _ e1r hs2.symm
      · rfl
  · intro Z
    obtain ⟨⟨⟨c, d, f⟩, ⟨d', c', g⟩, e1⟩, s, e2⟩ := Z
    have hc0 := congrArg Prod.fst e1
    have hd0 := congrArg Prod.snd e1
    have hc : c = c' := hc0
    have hd : d = d' := hd0
    subst hc; subst hd
    have hs0 := congrArg Comma.left e2
    have hs : c = s := hs0
    subst hs
    have hfg0 := comma_mk_inj e2
    have hfg : f ≫ g = φ.app c := (mid_refl f g rfl).symm.trans hfg0
    exact ⟨{ c := c, d := d, f := f, g := g, fac := hfg }, rfl⟩

end CommaS

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 6: the two-element poset recovers `Fact φ` -/

section TwoS

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D] {F G : C ⥤ D}

theorem two_lt : TwoPoset.zero < TwoPoset.one :=
  ⟨Or.inl rfl, by rintro (h | h) <;> cases h⟩

def twoFun (φ : F ⟶ G) : PosetBiLaxLim (twoPosetSystem φ) ⥤ Fact φ where
  obj X :=
    { c := X.obj TwoPoset.zero
      d := X.obj TwoPoset.one
      f := X.f two_lt
      g := X.g two_lt
      fac := X.fac two_lt }
  map m :=
    { left := PosetBiLaxLimHom.comp m TwoPoset.zero
      mid := PosetBiLaxLimHom.comp m TwoPoset.one
      wL := PosetBiLaxLimHom.wL m two_lt
      wR := PosetBiLaxLimHom.wR m two_lt }
  map_id _ := rfl
  map_comp _ _ := rfl

def twoComp (φ : F ⟶ G) {X Y : PosetBiLaxLim (twoPosetSystem φ)}
    (h : (twoFun φ).obj X ⟶ (twoFun φ).obj Y) : ∀ p : TwoPoset, X.obj p ⟶ Y.obj p
  | TwoPoset.zero => FactHom.left h
  | TwoPoset.one => FactHom.mid h

def twoObj (φ : F ⟶ G) (Y : Fact φ) : ∀ p : TwoPoset, (twoPosetSystem φ).C p
  | TwoPoset.zero => Y.c
  | TwoPoset.one => Y.d

def twoInvObj (φ : F ⟶ G) (Y : Fact φ) : PosetBiLaxLim (twoPosetSystem φ) where
  obj := twoObj φ Y
  f := fun {p q} h => by
    cases p <;> cases q
    · exact absurd h.2 (by intro h'; exact h' (Or.inl rfl))
    · exact Y.f
    · exact absurd h.1 (by rintro (h' | h') <;> cases h')
    · exact absurd h.2 (by intro h'; exact h' (Or.inr rfl))
  g := fun {p q} h => by
    cases p <;> cases q
    · exact absurd h.2 (by intro h'; exact h' (Or.inl rfl))
    · exact Y.g
    · exact absurd h.1 (by rintro (h' | h') <;> cases h')
    · exact absurd h.2 (by intro h'; exact h' (Or.inr rfl))
  fac := fun {p q} h => by
    cases p <;> cases q
    · exact absurd h.2 (by intro h'; exact h' (Or.inl rfl))
    · exact Y.fac
    · exact absurd h.1 (by rintro (h' | h') <;> cases h')
    · exact absurd h.2 (by intro h'; exact h' (Or.inr rfl))

theorem clause6 (φ : F ⟶ G) : Nonempty (PosetBiLaxLim (twoPosetSystem φ) ≌ Fact φ) := by
  apply nonempty_equiv_of (twoFun φ)
  · intro X Y a b h
    apply bi_hom_ext
    intro p
    cases p
    · exact congrArg FactHom.left h
    · exact congrArg FactHom.mid h
  · intro X Y h
    refine ⟨{ comp := twoComp φ h, wL := ?_, wR := ?_ }, ?_⟩
    · intro p q hpq
      cases p <;> cases q
      · exact absurd hpq.2 (by intro h'; exact h' (Or.inl rfl))
      · exact FactHom.wL h
      · exact absurd hpq.1 (by rintro (h' | h') <;> cases h')
      · exact absurd hpq.2 (by intro h'; exact h' (Or.inr rfl))
    · intro p q hpq
      cases p <;> cases q
      · exact absurd hpq.2 (by intro h'; exact h' (Or.inl rfl))
      · exact FactHom.wR h
      · exact absurd hpq.1 (by rintro (h' | h') <;> cases h')
      · exact absurd hpq.2 (by intro h'; exact h' (Or.inr rfl))
    · exact fact_hom_ext _ _ rfl rfl
  · intro Y
    exact ⟨twoInvObj φ Y, rfl⟩

end TwoS

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 5, first part: `PosetBiLaxLim S ≌ PosetCommaPullback S` -/

section PosetPB

variable {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P)

theorem posFun_eq (X : PosetBiLaxLim S) (hh : ∀ q : P, X.obj q = X.obj q) :
    (⟨X.obj, X.obj, fun {_ q} h => X.f h ≫ eqToHom (hh q) ≫ X.g h⟩ : PosetDiagCone S) =
      ⟨X.obj, X.obj, fun {p _} h => (S.φ h).app (X.obj p)⟩ :=
  diag_mk_congr (fun h => (mid_refl (X.f h) (X.g h) _).trans (X.fac h))

def posFun : PosetBiLaxLim S ⥤ PosetCommaPullback S where
  obj X :=
    { fst :=
        { fst := { obj := X.obj, f := fun {_ _} h => X.f h }
          snd := { obj := X.obj, g := fun {_ _} h => X.g h }
          eq_obj := rfl }
      snd := ⟨X.obj⟩
      eq_obj := posFun_eq S X (fun _ => rfl) }
  map {X Y} m :=
    { fst :=
        { fst := { comp := PosetBiLaxLimHom.comp m, wL := fun {_ _} h => PosetBiLaxLimHom.wL m h }
          snd := { comp := PosetBiLaxLimHom.comp m, wR := fun {_ _} h => PosetBiLaxLimHom.wR m h }
          eq_hom := conj_of_eq _ _ rfl _ _ }
      snd := ⟨PosetBiLaxLimHom.comp m⟩
      eq_hom := diag_sq_of_eq (posFun_eq S X (fun _ => rfl)) (posFun_eq S Y (fun _ => rfl)) _ _
        (fun _ => rfl) (fun _ => rfl) }
  map_id _ := sp_hom_ext _ _ (sp_hom_ext _ _ rfl rfl) rfl
  map_comp _ _ := sp_hom_ext _ _ (sp_hom_ext _ _ rfl rfl) rfl

theorem clause5a : Nonempty (PosetBiLaxLim S ≌ PosetCommaPullback S) := by
  apply nonempty_equiv_of (posFun S)
  · intro X Y a b h
    apply bi_hom_ext
    intro p
    exact congrArg (fun m : (posFun S).obj X ⟶ (posFun S).obj Y =>
      PiHom.app (StrictPullbackHom.snd m) p) h
  · intro X Y h
    have e1 : (posetLeftProj S).map (StrictPullbackHom.fst (StrictPullbackHom.fst h)) =
        (posetRightProj S).map (StrictPullbackHom.snd (StrictPullbackHom.fst h)) :=
      conj_refl_eq _ _ _ _ (StrictPullbackHom.eq_hom (StrictPullbackHom.fst h))
    have hAB : ∀ p : P,
        PosetLeftLaxLimHom.comp (StrictPullbackHom.fst (StrictPullbackHom.fst h)) p =
        PosetRightLaxLimHom.comp (StrictPullbackHom.snd (StrictPullbackHom.fst h)) p :=
      fun p => congrArg (fun t => PiHom.app t p) e1
    obtain ⟨h2l, h2r⟩ := diag_sq_eq (posFun_eq S X (fun _ => rfl)) (posFun_eq S Y (fun _ => rfl))
      _ _ (StrictPullbackHom.eq_hom h)
    have hAs : ∀ p : P,
        PosetLeftLaxLimHom.comp (StrictPullbackHom.fst (StrictPullbackHom.fst h)) p =
        PiHom.app (StrictPullbackHom.snd h) p := fun p => h2l p
    refine ⟨{ comp := PosetLeftLaxLimHom.comp (StrictPullbackHom.fst (StrictPullbackHom.fst h))
              wL := ?_, wR := ?_ }, ?_⟩
    · intro p q hpq
      exact PosetLeftLaxLimHom.wL (StrictPullbackHom.fst (StrictPullbackHom.fst h)) hpq
    · intro p q hpq
      exact (congrArg (fun t => t ≫ Y.g hpq) (hAB q)).trans
        ((PosetRightLaxLimHom.wR (StrictPullbackHom.snd (StrictPullbackHom.fst h)) hpq).trans
          (congrArg (fun t => X.g hpq ≫ (S.G hpq).map t) (hAB p).symm))
    · apply sp_hom_ext
      · apply sp_hom_ext
        · exact left_hom_ext _ _ (fun p => rfl)
        · exact right_hom_ext _ _ (fun p => hAB p)
      · exact pi_hom_ext _ _ (fun p => hAs p)
  · intro Z
    obtain ⟨⟨⟨o, f⟩, ⟨o', g⟩, e1⟩, ⟨s⟩, e2⟩ := Z
    have ho0 := congrArg PiObj.val e1
    have ho : o = o' := ho0
    subst ho
    have hs0 := congrArg PosetDiagCone.objL e2
    have hs : o = s := hs0
    subst hs
    have hfg : ∀ {p q : P} (h : p < q), f h ≫ g h = (S.φ h).app (o p) := by
      intro p q h
      exact (mid_refl (f h) (g h) rfl).symm.trans (diag_mk_inj e2 h)
    exact ⟨{ obj := o, f := fun {_ _} h => f h, g := fun {_ _} h => g h,
             fac := fun {_ _} h => hfg h }, rfl⟩

end PosetPB

end MO491705

namespace MO491705

open CategoryTheory OMA.S_mo_491705

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! Clause 5, second and third parts: poset-indexed initial / terminal collapse -/

section PosetCollapse

variable {P : Type u} [PartialOrder P] (S : PosetNatSystem.{u, u₁, v₁} P)

def pInitFun : PosetBiLaxLim S ⥤ PosetRightLaxLim S where
  obj X := { obj := X.obj, g := fun {_ _} h => X.g h }
  map m := { comp := PosetBiLaxLimHom.comp m, wR := fun {_ _} h => PosetBiLaxLimHom.wR m h }
  map_id _ := rfl
  map_comp _ _ := rfl

def pTermFun : PosetBiLaxLim S ⥤ PosetLeftLaxLim S where
  obj X := { obj := X.obj, f := fun {_ _} h => X.f h }
  map m := { comp := PosetBiLaxLimHom.comp m, wL := fun {_ _} h => PosetBiLaxLimHom.wL m h }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem clause5b (hF : ∀ {p q : P} (h : p < q) (c : S.C p), IsInitialObj ((S.F h).obj c)) :
    Nonempty (PosetBiLaxLim S ≌ PosetRightLaxLim S) := by
  apply nonempty_equiv_of (pInitFun S)
  · intro X Y a b h
    apply bi_hom_ext
    intro p
    exact congrArg (fun m : (pInitFun S).obj X ⟶ (pInitFun S).obj Y =>
      PosetRightLaxLimHom.comp m p) h
  · intro X Y h
    refine ⟨{ comp := PosetRightLaxLimHom.comp h, wL := ?_, wR := ?_ }, ?_⟩
    · intro p q hpq
      exact init_uniq (hF hpq (X.obj p)) _ _
    · intro p q hpq
      exact PosetRightLaxLimHom.wR h hpq
    · exact right_hom_ext _ _ (fun p => rfl)
  · intro Z
    exact ⟨{ obj := Z.obj
             f := fun {p q} hpq => Classical.choose (hF hpq (Z.obj p) (Z.obj q))
             g := fun {_ _} hpq => Z.g hpq
             fac := fun {p _} hpq => init_uniq (hF hpq (Z.obj p)) _ _ }, rfl⟩

theorem clause5c (hG : ∀ {p q : P} (h : p < q) (c : S.C p), IsTerminalObj ((S.G h).obj c)) :
    Nonempty (PosetBiLaxLim S ≌ PosetLeftLaxLim S) := by
  apply nonempty_equiv_of (pTermFun S)
  · intro X Y a b h
    apply bi_hom_ext
    intro p
    exact congrArg (fun m : (pTermFun S).obj X ⟶ (pTermFun S).obj Y =>
      PosetLeftLaxLimHom.comp m p) h
  · intro X Y h
    refine ⟨{ comp := PosetLeftLaxLimHom.comp h, wL := ?_, wR := ?_ }, ?_⟩
    · intro p q hpq
      exact PosetLeftLaxLimHom.wL h hpq
    · intro p q hpq
      exact term_uniq (hG hpq (Y.obj p)) _ _
    · exact left_hom_ext _ _ (fun p => rfl)
  · intro Z
    exact ⟨{ obj := Z.obj
             f := fun {_ _} hpq => Z.f hpq
             g := fun {p q} hpq => Classical.choose (hG hpq (Z.obj p) (Z.obj q))
             fac := fun {p _} hpq => term_uniq (hG hpq (Z.obj p)) _ _ }, rfl⟩

end PosetCollapse

end MO491705

theorem OMA.solution : type_of% @OMA.S_mo_491705.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ D _ F G φ
    exact ⟨MO491705.clause1a φ, MO491705.clause1b φ⟩
  · intro C _ D _ E _ F G φ
    exact MO491705.clause2 φ
  · exact MO491705.clause3
  · intro C _ D _ F G φ
    exact MO491705.clause4 φ
  · intro P _ S
    exact ⟨MO491705.clause5a S, fun hF => MO491705.clause5b S (fun h c => hF h c),
      fun hG => MO491705.clause5c S (fun h c => hG h c)⟩
  · intro C D _ _ F G φ
    exact MO491705.clause6 φ

