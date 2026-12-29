/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Affine

/-!
# Cocycles and extensions of the base field

Consider cocycles with values in `ℤ/n` on schemes over a field containing a primitive `n`-th root of
unity, with `n` invertible. A cocycle becomes a coboundary at every point with values in a separably
closed field (`trivialOn_of_isSepClosed`). On a scheme with only constant functions over a field
`F`, a cocycle that is a coboundary after an extension of `F` and at a rational point is a
coboundary (`isCoboundary_of_trivialOn_fieldExtension`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct Opposite
open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ContCocycle

section SepClosed

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {ζ : K}

omit [NeZero n] in
-- Being a section can be checked on affine test schemes.
private lemma IsSection.of_affine {W T : Scheme.{u}} {p : W ⟶ T} {c : ContCocycle p (ZMod n)}
    {t : T ⟶ Spec (.of K)} {s : Γ(W, ⊤)}
    (h : ∀ ⦃R : CommRingCat.{u}⦄ (a b : Spec R ⟶ W) (h : a ≫ p = b ≫ p) (e : Γ(Spec R, ⊤)),
      IsRootFn ζ (a ≫ p ≫ t) (c.val a b h) e → b.appTop.hom s = e * a.appTop.hom s) :
    IsSection ζ c t s := by
  intro Z a b hab e he
  have key {R : CommRingCat.{u}} (j : Spec R ⟶ Z) :
      j.appTop.hom (b.appTop.hom s) = j.appTop.hom (e * a.appTop.hom s) := by
    have h1 := h (j ≫ a) (j ≫ b) (by rw [Category.assoc, Category.assoc, hab]) (j.appTop.hom e)
      (isRootFn_val_comp he _ rfl rfl _)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h1
    refine Eq.trans h1 ?_
    exact (j.appTop.hom.map_mul _ _).symm
  exact Scheme.OpenCover.ext_elem _ _ Z.affineCover fun x ↦ key (Z.affineCover.f x)

-- Separably closed fields. Let `T` be a scheme over a field containing a primitive `n`-th root of
-- unity, with `n` invertible, and `p : W ⟶ T` an affine, flat and surjective morphism. A cocycle
-- for `p` with values in `ℤ/n` becomes a coboundary after pullback to any point of `T` with values
-- in a separably closed field.
theorem trivialOn_of_isSepClosed {W T : Scheme.{u}} {p : W ⟶ T} [Flat p] [Surjective p]
    [IsAffineHom p] (c : ContCocycle p (ZMod n)) (t : T ⟶ Spec (.of K)) (hn : (n : K) ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (g : Spec (.of Ω) ⟶ T) :
    c.TrivialOn g := by
  have : IsAffine (pullback g p) := isAffine_of_isAffineHom (pullback.fst g p)
  obtain ⟨m, f, f', hf, hf', hff⟩ := exists_isSection_family hn hζ (c.pull g) (g ≫ t)
  let q : Ω →+* Γ(pullback g p, ⊤) := constFn (pullback.fst g p)
  have : Nonempty (pullback g p : Scheme.{u}) := by
    obtain ⟨w, -⟩ := (pullback.fst g p).surjective (IsLocalRing.closedPoint Ω)
    exact ⟨w⟩
  have : Nontrivial Γ(pullback g p, ⊤) := by
    have : Nonempty (⊤ : (pullback g p).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    exact Scheme.component_nontrivial _ _
  have hinv (s : Γ(pullback g p, ⊤)) (hs : ∃ r, (pullback.fst g p).appTop.hom r = s) :
      ∃ x, q x = s := by
    obtain ⟨r, rfl⟩ := hs
    refine ⟨(Scheme.ΓSpecIso (.of Ω)).hom.hom r, ?_⟩
    exact congrArg (pullback.fst g p).appTop.hom
      (congrArg (fun φ ↦ φ.hom r) (Scheme.ΓSpecIso (.of Ω)).hom_inv_id)
  choose l hl using fun i ↦ hinv _ (exists_appTop_eq (pullback.fst g p) _
    ((hf i).mul_neg hn hζ (hf' i)))
  choose a ha using fun i ↦ hinv _ (exists_appTop_eq (pullback.fst g p) _ ((hf i).pow hζ))
  have h1 : ∑ i, l i = 1 := q.injective (by rw [map_sum, map_one, ← hff]; simp [hl])
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra! h
    simp [h] at h1
  have hai : a i ≠ 0 := by
    intro h0
    have : q (l i ^ n) = 0 := by rw [map_pow, hl, mul_pow, ← ha, h0, map_zero, zero_mul]
    rw [map_eq_zero] at this
    exact hi (pow_eq_zero_iff (NeZero.ne n) |>.1 this)
  have : NeZero (n : Ω) := by
    let r : K →+* Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom.comp (constFn (g ≫ t))
    exact ⟨fun h0 ↦ hn (r.injective (by rw [map_natCast, h0, map_zero]))⟩
  obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (a i)⁻¹ n
  have hs : (q r * f i) ^ n = 1 := by
    rw [mul_pow, ← ha, ← map_pow, hr, ← map_mul, inv_mul_cancel₀ hai, map_one]
  obtain ⟨b, hb⟩ := exists_isRootFn_of_pow_eq_one hζ (pullback.fst g p ≫ g ≫ t) hs
  exact ⟨b, IsSection.hasPrimitive hζ ((hf i).appTop_mul _) hb⟩

end SepClosed

section BaseChange

variable {W Z S S' : Scheme.{u}} {p : W ⟶ Z} {z : Z ⟶ S} {φ : S' ⟶ S}
  {M : Type*} [TopologicalSpace M]

-- Let `W ⟶ Z ⟶ S` and `S' ⟶ S` be morphisms of schemes, and `b` a continuous function on the base
-- change of `W` to `S'`. The value of `b` at a point `α` of `W` and a point `β` of `S'`, with
-- values in a scheme `V` and with the same image in `S`, is a continuous function on `V`.
noncomputable def pairVal (b : C((pullback (pullback.fst z φ) p : Scheme.{u}), M)) {V : Scheme.{u}}
    (α : V ⟶ W) (β : V ⟶ S') (h : (α ≫ p) ≫ z = β ≫ φ) : C(V, M) :=
  b.comp (pullback.lift (pullback.lift (α ≫ p) β h) α (pullback.lift_fst _ _ _)).base.hom

lemma pairVal_comp (b : C((pullback (pullback.fst z φ) p : Scheme.{u}), M)) {V V' : Scheme.{u}}
    (α : V ⟶ W) (β : V ⟶ S') (h : (α ≫ p) ≫ z = β ≫ φ) (τ : V' ⟶ V) {α' : V' ⟶ W} {β' : V' ⟶ S'}
    (hα : τ ≫ α = α') (hβ : τ ≫ β = β') (h' : (α' ≫ p) ≫ z = β' ≫ φ) :
    (pairVal b α β h).comp τ.base.hom = pairVal b α' β' h' := by
  subst hα hβ
  have : τ ≫ pullback.lift (pullback.lift (α ≫ p) β h) α (pullback.lift_fst _ _ _) =
      pullback.lift (pullback.lift ((τ ≫ α) ≫ p) (τ ≫ β) h') (τ ≫ α) (pullback.lift_fst _ _ _) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [pairVal, pairVal, ← this]
  rfl

variable [AddCommGroup M] [IsTopologicalAddGroup M]

-- The value of a cocycle on a pair of points over the same point of the new base is the difference
-- of the values of a primitive of its base change.
lemma HasPrimitive.pairVal_sub {c : ContCocycle p M}
    {b : C((pullback (pullback.fst z φ) p : Scheme.{u}), M)}
    (hb : (c.pull (pullback.fst z φ)).HasPrimitive b) {V : Scheme.{u}} (α₁ α₂ : V ⟶ W) (β : V ⟶ S')
    (h : α₁ ≫ p = α₂ ≫ p) (h₁ : (α₁ ≫ p) ≫ z = β ≫ φ) (h₂ : (α₂ ≫ p) ≫ z = β ≫ φ) :
    c.val α₁ α₂ h = pairVal b α₂ β h₂ - pairVal b α₁ β h₁ := by
  have := hb (pullback.lift (pullback.lift (α₁ ≫ p) β h₁) α₁ (pullback.lift_fst _ _ _))
    (pullback.lift (pullback.lift (α₂ ≫ p) β h₂) α₂ (pullback.lift_fst _ _ _)) (by
      rw [pullback.lift_fst, pullback.lift_fst]
      congr 1)
  refine Eq.trans (c.val_congr ?_ ?_ _ _) this
  · exact (pullback.lift_snd _ _ _).symm
  · exact (pullback.lift_snd _ _ _).symm

private lemma pairVal_sub_eq {c : ContCocycle p M} [Subsingleton S']
    {b : C((pullback (pullback.fst z φ) p : Scheme.{u}), M)}
    (hb : (c.pull (pullback.fst z φ)).HasPrimitive b) {z₀ : S ⟶ Z}
    {b₀ : C((pullback z₀ p : Scheme.{u}), M)} (hb₀ : (c.pull z₀).HasPrimitive b₀)
    {V₁ V₂ : Scheme.{u}} {α₁ : V₁ ⟶ W} {β₁ : V₁ ⟶ S'} {α₂ : V₂ ⟶ W} {β₂ : V₂ ⟶ S'}
    (h₁ : (α₁ ≫ p) ≫ z = β₁ ≫ φ) (h₂ : (α₂ ≫ p) ≫ z = β₂ ≫ φ)
    (h₁' : (β₁ ≫ φ) ≫ z₀ = α₁ ≫ p) (h₂' : (β₂ ≫ φ) ≫ z₀ = α₂ ≫ p) (v₁ : V₁) (v₂ : V₂) :
    pairVal b α₁ β₁ h₁ v₁ - b₀ (pullback.lift (β₁ ≫ φ) α₁ h₁' v₁) =
      pairVal b α₂ β₂ h₂ v₂ - b₀ (pullback.lift (β₂ ≫ φ) α₂ h₂' v₂) := by
  obtain ⟨v, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback v₁ v₂
    (Subsingleton.elim (β₁ v₁) (β₂ v₂))
  have hfg : pullback.fst β₁ β₂ ≫ β₁ = pullback.snd β₁ β₂ ≫ β₂ := pullback.condition
  generalize pullback.fst β₁ β₂ = f at *
  generalize pullback.snd β₁ β₂ = g at *
  have h3 : (f ≫ α₁) ≫ p = (g ≫ α₂) ≫ p := by
    rw [Category.assoc, Category.assoc, ← h₁', ← h₂', ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, hfg]
  have h4 := hb.pairVal_sub (f ≫ α₁) (g ≫ α₂) (f ≫ β₁) h3
    (by rw [Category.assoc, Category.assoc, ← Category.assoc α₁, h₁, Category.assoc])
    (by rw [Category.assoc, Category.assoc, ← Category.assoc α₂, h₂, hfg, Category.assoc])
  have h5 := hb₀ (f ≫ pullback.lift (β₁ ≫ φ) α₁ h₁') (g ≫ pullback.lift (β₂ ≫ φ) α₂ h₂') (by
    rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
      hfg, Category.assoc])
  have h6 := (c.val_congr (by rw [Category.assoc, pullback.lift_snd])
    (by rw [Category.assoc, pullback.lift_snd]) _ h3).symm.trans h5
  rw [h4, ← pairVal_comp b α₁ β₁ h₁ f rfl rfl, ← pairVal_comp b α₂ β₂ h₂ g rfl hfg.symm] at h6
  have h7 := congrArg (fun φ : C(_, M) ↦ φ v) h6
  have h8 : pairVal b α₂ β₂ h₂ (g v) - pairVal b α₁ β₁ h₁ (f v) =
      b₀ (pullback.lift (β₂ ≫ φ) α₂ h₂' (g v)) - b₀ (pullback.lift (β₁ ≫ φ) α₁ h₁' (f v)) := h7
  rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub, ← neg_sub (b₀ _) (b₀ _), h8]

-- Two trivialisations of a cocycle over a point, one of them after a base change `S' → S` with `S'`
-- a point, differ by a constant.
private lemma exists_pairVal_eq_add {c : ContCocycle p M} [Subsingleton S']
    {b : C((pullback (pullback.fst z φ) p : Scheme.{u}), M)}
    (hb : (c.pull (pullback.fst z φ)).HasPrimitive b) {z₀ : S ⟶ Z}
    {b₀ : C((pullback z₀ p : Scheme.{u}), M)} (hb₀ : (c.pull z₀).HasPrimitive b₀) :
    ∃ k₀ : M, ∀ {V : Scheme.{u}} (α : V ⟶ W) (β : V ⟶ S') (h : (α ≫ p) ≫ z = β ≫ φ)
      (h₀ : (β ≫ φ) ≫ z₀ = α ≫ p) (v : V),
      pairVal b α β h v = b₀ (pullback.lift (β ≫ φ) α h₀ v) + k₀ := by
  by_cases H : ∃ (V : Scheme.{u}) (α : V ⟶ W) (β : V ⟶ S') (_ : (α ≫ p) ≫ z = β ≫ φ)
      (_ : (β ≫ φ) ≫ z₀ = α ≫ p), Nonempty V
  · obtain ⟨V, α, β, h, h₀, ⟨v⟩⟩ := H
    refine ⟨pairVal b α β h v - b₀ (pullback.lift (β ≫ φ) α h₀ v), fun α' β' h' h₀' v' ↦ ?_⟩
    rw [← pairVal_sub_eq hb hb₀ h' h h₀' h₀ v' v]
    abel
  · exact ⟨0, fun {V} α β h h₀ v ↦ (H ⟨V, α, β, h, h₀, ⟨v⟩⟩).elim⟩

-- A primitive after base change can be chosen to agree with a given primitive at a point.
private lemma exists_normalized {c : ContCocycle p M} [Subsingleton S']
    (h : c.TrivialOn (pullback.fst z φ)) {z₀ : S ⟶ Z}
    {b₀ : C((pullback z₀ p : Scheme.{u}), M)} (hb₀ : (c.pull z₀).HasPrimitive b₀) :
    ∃ b : C((pullback (pullback.fst z φ) p : Scheme.{u}), M),
      (c.pull (pullback.fst z φ)).HasPrimitive b ∧
      ∀ {V : Scheme.{u}} (α : V ⟶ W) (β : V ⟶ S') (h : (α ≫ p) ≫ z = β ≫ φ)
        (h₀ : (β ≫ φ) ≫ z₀ = α ≫ p),
        pairVal b α β h = b₀.comp (pullback.lift (β ≫ φ) α h₀).base.hom := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨k₀, hk₀⟩ := exists_pairVal_eq_add hb hb₀
  refine ⟨b - ContinuousMap.const _ k₀, fun Z a b' hab ↦ ?_, fun α β h h₀ ↦ ?_⟩
  · rw [hb a b' hab]
    ext x
    change _ = (_ - k₀) - (_ - k₀)
    rw [sub_sub_sub_cancel_right]
    rfl
  · ext v
    have := hk₀ α β h h₀ v
    change pairVal b α β h v - k₀ = _
    rw [this, add_sub_cancel_right]
    rfl

end BaseChange

section Retraction

variable {F F' : Type*} [Field F] [Field F'] [Algebra F F'] (l : F' →ₗ[F] F)
  {E E' : Type*} [CommRing E] [Algebra F E] [CommRing E'] [Algebra F E']

variable (E) in
-- The linear map `E ⊗ F' → E` given by a linear form on `F'`.
private noncomputable def retraction : E ⊗[F] F' →ₗ[F] E :=
  (TensorProduct.rid F E).toLinearMap ∘ₗ l.lTensor E

private lemma retraction_mul (e : E) (x : E ⊗[F] F') :
    retraction l E ((e ⊗ₜ[F] (1 : F')) * x) = e * retraction l E x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
  | tmul a b => simp [retraction]

private lemma retraction_map (g : E →ₐ[F] E') (x : E ⊗[F] F') :
    retraction l E' (Algebra.TensorProduct.map g (AlgHom.id F F') x) = g (retraction l E x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b => simp [retraction]

private lemma retraction_tmul_one (hl : l 1 = 1) (e : E) :
    retraction l E (e ⊗ₜ[F] (1 : F')) = e := by simp [retraction, hl]

variable (F F') in
private lemma exists_linearMap_one : ∃ l : F' →ₗ[F] F, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F F').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F F').injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩

end Retraction

section FieldExtension

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {ζ : K}

section Point

variable {W Z : Scheme.{u}} [IsAffine W] {p : W ⟶ Z} (F F' : Type u) [Field F] [Field F']
  [Algebra F F'] {z : Z ⟶ Spec (.of F)} {E : Type u} [CommRing E] [Algebra F E]

-- The projection of `Spec (E ⊗ F')` to `Spec E`.
private noncomputable abbrev projLeft (E : Type u) [CommRing E] [Algebra F E] :
    Spec (.of (E ⊗[F] F')) ⟶ Spec (.of E) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

-- The projection of `Spec (E ⊗ F')` to `Spec F'`.
private noncomputable abbrev projRight (E : Type u) [CommRing E] [Algebra F E] :
    Spec (.of (E ⊗[F] F')) ⟶ Spec (.of F') :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := F) (A := E)
    (B := F')).toRingHom)

omit [Algebra F F'] in
private lemma affinePoint_eq (a : Spec (.of E) ⟶ W) :
    affinePoint ((Scheme.ΓSpecIso (.of E)).hom.hom.comp a.appTop.hom) = a := by
  apply ext_of_isAffine
  ext s
  exact (appTop_affinePoint _ s).trans
    (congrArg (fun φ ↦ φ.hom (a.appTop.hom s)) (Scheme.ΓSpecIso (.of E)).hom_inv_id)

private lemma projLeft_comp_affinePoint (g : Γ(W, ⊤) →+* E) :
    projLeft F F' E ≫ affinePoint g =
      affinePoint (Algebra.TensorProduct.includeLeftRingHom.comp g) :=
  (affinePoint_comp _ _).symm

private lemma specMap_map_comp_projLeft {E' : Type u} [CommRing E'] [Algebra F E'] (g : E →ₐ[F] E')
    (f : Γ(W, ⊤) →+* E) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map g (AlgHom.id F F')).toRingHom) ≫
      projLeft F F' E ≫ affinePoint f = projLeft F F' E' ≫ affinePoint (g.toRingHom.comp f) := by
  rw [projLeft_comp_affinePoint, projLeft_comp_affinePoint, ← affinePoint_comp]
  congr 1

omit [IsAffine W] in
private lemma specMap_map_comp_projRight {E' : Type u} [CommRing E'] [Algebra F E']
    (g : E →ₐ[F] E') :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map g (AlgHom.id F F')).toRingHom) ≫
      projRight F F' E = projRight F F' E' := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  simp

omit [IsAffine W] in
private lemma appTop_projLeft (e : Γ(Spec (.of E), ⊤)) :
    (projLeft F F' E).appTop.hom e = (Scheme.ΓSpecIso (.of (E ⊗[F] F'))).inv.hom
      ((Scheme.ΓSpecIso (.of E)).hom.hom e ⊗ₜ[F] (1 : F')) := by
  have h1 : (Scheme.ΓSpecIso (.of E)).inv.hom ((Scheme.ΓSpecIso (.of E)).hom.hom e) = e :=
    congrArg (fun φ ↦ φ.hom e) (Scheme.ΓSpecIso (.of E)).hom_inv_id
  conv_lhs => rw [← h1]
  exact congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (.of E)).hom.hom e))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := F) (A := E) (B := F')))).symm

private lemma projLeft_comp (g : Γ(W, ⊤) →+* E)
    (hg : ∀ x : F, g (constFn (p ≫ z) x) = algebraMap F E x) :
    ((projLeft F F' E ≫ affinePoint g) ≫ p) ≫ z =
      projRight F F' E ≫ Spec.map (CommRingCat.ofHom (algebraMap F F')) := by
  apply eq_of_constFn_eq
  intro x
  rw [Category.assoc, Category.assoc, constFn_comp, constFn_comp, appTop_affinePoint, hg,
    constFn_comp, constFn_specMap, ← constFn_specMap, ← constFn_comp, ← constFn_specMap,
    ← constFn_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, constFn_specMap, constFn_specMap]
  congr 1
  simp

end Point

-- Extension of the base field. Let `F` be an extension of a field containing a primitive `n`-th
-- root of unity, with `n` invertible, `Z` a scheme over `F` whose only global functions are the
-- elements of `F`, and `p : W ⟶ Z` a flat, surjective and quasi-compact morphism from an affine
-- scheme. A cocycle for `p` with values in `ℤ/n` that is a coboundary after an extension of `F` and
-- at a rational point of `Z` is a coboundary.
theorem isCoboundary_of_trivialOn_fieldExtension {W Z : Scheme.{u}} [IsAffine W] {p : W ⟶ Z}
    [Flat p] [Surjective p] [QuasiCompact p] {c : ContCocycle p (ZMod n)} (hn : (n : K) ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    (k₀ : Spec (.of F) ⟶ Spec (.of K)) (z : Z ⟶ Spec (.of F))
    (hz : ∀ r : Γ(Z, ⊤), ∃ x : F, constFn z x = r) (z₀ : Spec (.of F) ⟶ Z) (hz₀ : z₀ ≫ z = 𝟙 _)
    (h₀ : c.TrivialOn z₀)
    (h : c.TrivialOn (pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap F F'))))) :
    c.IsCoboundary := by
  obtain ⟨b₀, hb₀⟩ := h₀
  obtain ⟨b, hb, hbb₀⟩ := exists_normalized h hb₀
  let : Algebra F Γ(W, ⊤) := (constFn (p ≫ z)).toAlgebra
  -- the exponential of `b` at the universal point
  have hD := projLeft_comp (p := p) (z := z) F F' (RingHom.id Γ(W, ⊤)) (fun x ↦ rfl)
  obtain ⟨σ', hσ'⟩ := exists_isRootFn hζ
    (((projLeft F F' Γ(W, ⊤) ≫ affinePoint (RingHom.id _)) ≫ p) ≫ z ≫ k₀) (pairVal b _ _ hD)
  obtain ⟨σ, rfl⟩ : ∃ σ, (Scheme.ΓSpecIso (.of (Γ(W, ⊤) ⊗[F] F'))).inv.hom σ = σ' :=
    ⟨(Scheme.ΓSpecIso (.of (Γ(W, ⊤) ⊗[F] F'))).hom.hom σ',
      congrArg (fun φ ↦ φ.hom σ') (Scheme.ΓSpecIso (.of (Γ(W, ⊤) ⊗[F] F'))).hom_inv_id⟩
  have key {E : Type u} [CommRing E] [Algebra F E] (g : Γ(W, ⊤) →ₐ[F] E) (hE) :
      IsRootFn ζ (((projLeft F F' E ≫ affinePoint g.toRingHom) ≫ p) ≫ z ≫ k₀)
        (pairVal b (projLeft F F' E ≫ affinePoint g.toRingHom) (projRight F F' E) hE)
        ((Scheme.ΓSpecIso (.of (E ⊗[F] F'))).inv.hom
          (Algebra.TensorProduct.map g (AlgHom.id F F') σ)) := by
    have h1 := hσ'.comp (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map g (AlgHom.id F F')).toRingHom))
    have h2 := specMap_map_comp_projLeft F F' g (RingHom.id Γ(W, ⊤))
    rw [RingHom.comp_id] at h2
    rw [pairVal_comp b _ _ hD _ h2 (specMap_map_comp_projRight F F' g) hE] at h1
    have h3 : (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map g
        (AlgHom.id F F')).toRingHom)).appTop.hom
        ((Scheme.ΓSpecIso (.of (Γ(W, ⊤) ⊗[F] F'))).inv.hom σ) =
        (Scheme.ΓSpecIso (.of (E ⊗[F] F'))).inv.hom
          (Algebra.TensorProduct.map g (AlgHom.id F F') σ) :=
      congrArg (fun φ ↦ φ.hom σ) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (Algebra.TensorProduct.map g (AlgHom.id F F')).toRingHom)).symm
    rw [h3] at h1
    refine cast ?_ h1
    congr 1
    rw [← h2]
    simp only [Category.assoc]
  obtain ⟨l, hl⟩ := exists_linearMap_one F F'
  let s : Γ(W, ⊤) := retraction l Γ(W, ⊤) σ
  have hs : IsSection ζ c (z ≫ k₀) s := by
    refine IsSection.of_affine fun R a b' hab e he ↦ ?_
    let : Algebra F R := (((Scheme.ΓSpecIso (.of R)).hom.hom.comp a.appTop.hom).comp
      (constFn (p ≫ z))).toAlgebra
    let g₁ : Γ(W, ⊤) →ₐ[F] R := { (Scheme.ΓSpecIso (.of R)).hom.hom.comp a.appTop.hom with
      commutes' := fun x ↦ rfl }
    let g₂ : Γ(W, ⊤) →ₐ[F] R := { (Scheme.ΓSpecIso (.of R)).hom.hom.comp b'.appTop.hom with
      commutes' := fun x ↦ by
        change (Scheme.ΓSpecIso (.of R)).hom.hom (b'.appTop.hom (constFn (p ≫ z) x)) =
          (Scheme.ΓSpecIso (.of R)).hom.hom (a.appTop.hom (constFn (p ≫ z) x))
        rw [← constFn_comp, ← constFn_comp, ← Category.assoc, ← hab, Category.assoc] }
    have ha : affinePoint g₁.toRingHom = a := affinePoint_eq a
    have hb' : affinePoint g₂.toRingHom = b' := affinePoint_eq b'
    have h₁ := key g₁ (projLeft_comp F F' _ g₁.commutes)
    have h₂ := key g₂ (projLeft_comp F F' _ g₂.commutes)
    have hq : (projLeft F F' R ≫ affinePoint g₁.toRingHom) ≫ p =
        (projLeft F F' R ≫ affinePoint g₂.toRingHom) ≫ p := by
      rw [ha, hb', Category.assoc, Category.assoc, hab]
    have h₃ := isRootFn_val_comp he (projLeft F F' R) (by rw [ha]) (by rw [hb']) hq
    have h₄ : ((projLeft F F' R ≫ affinePoint g₁.toRingHom) ≫ p) ≫ z ≫ k₀ =
        ((projLeft F F' R ≫ affinePoint g₂.toRingHom) ≫ p) ≫ z ≫ k₀ := by rw [hq]
    rw [← Category.assoc] at h₃
    have h₅ := h₃.mul hζ h₁
    rw [hb.pairVal_sub _ _ (projRight F F' R) hq (projLeft_comp F F' _ g₁.commutes)
      (projLeft_comp F F' _ g₂.commutes), sub_add_cancel, h₄] at h₅
    have h₆ := h₂.unique hn h₅
    rw [appTop_projLeft, ← map_mul] at h₆
    have h₈ := congrArg (retraction l R) ((ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (R ⊗[F] F'))).inv).injective h₆)
    rw [retraction_mul, retraction_map, retraction_map] at h₈
    have h₉ : Function.Injective (Scheme.ΓSpecIso (.of R)).hom.hom :=
      Function.LeftInverse.injective (g := (Scheme.ΓSpecIso (.of R)).inv.hom) fun s ↦
        congrArg (fun φ ↦ φ.hom s) (Scheme.ΓSpecIso (.of R)).hom_inv_id
    apply h₉
    rw [map_mul]
    exact h₈
  have hs1 : s ^ n = 1 := by
    obtain ⟨r, hr⟩ := exists_appTop_eq p (s ^ n) (hs.pow hζ)
    obtain ⟨x, rfl⟩ := hz r
    rw [← constFn_comp] at hr
    obtain ⟨w₀, -⟩ := (pullback.fst z₀ p).surjective (IsLocalRing.closedPoint F)
    obtain ⟨κ, _, a, v₀, hav⟩ : ∃ (κ : Type u) (_ : Field κ) (a : Spec (.of κ) ⟶ W)
        (v₀ : Spec (.of κ) ⟶ Spec (.of F)), v₀ ≫ z₀ = a ≫ p :=
      ⟨(pullback z₀ p).residueField w₀, inferInstance,
        (pullback z₀ p).fromSpecResidueField w₀ ≫ pullback.snd z₀ p,
        (pullback z₀ p).fromSpecResidueField w₀ ≫ pullback.fst z₀ p, by
          rw [Category.assoc, Category.assoc, pullback.condition]⟩
    let : Algebra F κ := (((Scheme.ΓSpecIso (.of κ)).hom.hom.comp a.appTop.hom).comp
      (constFn (p ≫ z))).toAlgebra
    let g : Γ(W, ⊤) →ₐ[F] κ := { (Scheme.ΓSpecIso (.of κ)).hom.hom.comp a.appTop.hom with
      commutes' := fun x ↦ rfl }
    have ha : affinePoint g.toRingHom = a := affinePoint_eq a
    have hE := projLeft_comp F F' (p := p) (z := z) _ g.commutes
    have h₁ := key g hE
    have hap : (projLeft F F' κ ≫ affinePoint g.toRingHom) ≫ p = projLeft F F' κ ≫ v₀ ≫ z₀ := by
      rw [ha, Category.assoc, hav]
    have hqv : projRight F F' κ ≫ Spec.map (CommRingCat.ofHom (algebraMap F F')) =
        projLeft F F' κ ≫ v₀ := by
      rw [← hE, hap, Category.assoc, Category.assoc, hz₀, Category.comp_id]
    have h₂ : (projRight F F' κ ≫ Spec.map (CommRingCat.ofHom (algebraMap F F'))) ≫ z₀ =
        (projLeft F F' κ ≫ affinePoint g.toRingHom) ≫ p := by
      rw [hqv, hap, Category.assoc]
    have h₂' : pullback.lift _ _ h₂ = projLeft F F' κ ≫ pullback.lift v₀ a hav := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hqv]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ha]
    rw [hbb₀ _ _ _ h₂, h₂', hap, Category.assoc, Category.assoc, reassoc_of% hz₀] at h₁
    obtain ⟨s₀, hs₀⟩ := exists_isRootFn hζ (v₀ ≫ k₀)
      (b₀.comp (pullback.lift v₀ a hav).base.hom)
    have h₃ := h₁.unique hn (hs₀.comp (projLeft F F' κ))
    rw [appTop_projLeft] at h₃
    have h₄ := congrArg (retraction l κ) ((ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (κ ⊗[F] F'))).inv).injective h₃)
    rw [retraction_map, retraction_tmul_one l hl] at h₄
    have h₅ : g s ^ n = 1 := by
      rw [h₄, ← map_pow, hs₀.1, map_one]
    rw [← map_pow, ← hr] at h₅
    have h₆ : algebraMap F κ x = algebraMap F κ 1 := (g.commutes x).symm.trans (h₅.trans
      (map_one _).symm)
    rw [← hr, (algebraMap F κ).injective h₆, map_one]
  obtain ⟨b₁, hb₁⟩ := exists_isRootFn_of_pow_eq_one hζ (p ≫ z ≫ k₀) hs1
  exact ⟨b₁, hs.hasPrimitive hζ hb₁⟩

end FieldExtension

end AlgebraicGeometry.ContCocycle
