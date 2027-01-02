/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Continuous Čech cocycles of a morphism of schemes

A continuous Čech cocycle for a morphism of schemes `p : Y ⟶ X` with values in a topological group
`M` is given on points: a continuous function `val a b : Z → M` for every scheme `Z` and every pair
`a b : Z ⟶ Y` over the same morphism to `X`, natural in `Z`, with `val a b + val b d = val a d`.
By naturality it is determined by one continuous function on `Y ×_X Y`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

-- A continuous Čech cocycle for a morphism of schemes `p : Y ⟶ X` with values in a commutative
-- topological group `M`: a continuous function `val a b : Z → M` for every scheme `Z` and all
-- morphisms `a b : Z ⟶ Y` with `a ≫ p = b ≫ p`, compatible with composition with morphisms
-- `Z' ⟶ Z`, such that `val a b + val b d = val a d`.
structure ContCocycle {Y X : Scheme.{u}} (p : Y ⟶ X) (M : Type*) [TopologicalSpace M]
    [AddCommGroup M] [IsTopologicalAddGroup M] where
  -- The value on a pair of points.
  val : ∀ {Z : Scheme.{u}} (a b : Z ⟶ Y), a ≫ p = b ≫ p → C(Z, M)
  val_comp : ∀ {Z' Z : Scheme.{u}} (t : Z' ⟶ Z) (a b : Z ⟶ Y) (h : a ≫ p = b ≫ p)
    (h' : (t ≫ a) ≫ p = (t ≫ b) ≫ p), val (t ≫ a) (t ≫ b) h' = (val a b h).comp t.base.hom
  val_add : ∀ {Z : Scheme.{u}} (a b d : Z ⟶ Y) (h : a ≫ p = b ≫ p) (h' : b ≫ p = d ≫ p),
    val a b h + val b d h' = val a d (h.trans h')

namespace ContCocycle

variable {Y X : Scheme.{u}} {p : Y ⟶ X} {M : Type*} [TopologicalSpace M] [AddCommGroup M]
  [IsTopologicalAddGroup M] (c : ContCocycle p M)

lemma val_congr {Z : Scheme.{u}} {a b a' b' : Z ⟶ Y} (ha : a = a') (hb : b = b')
    (h : a ≫ p = b ≫ p) (h' : a' ≫ p = b' ≫ p) : c.val a b h = c.val a' b' h' := by
  subst ha hb
  rfl

lemma val_self {Z : Scheme.{u}} (a : Z ⟶ Y) : c.val a a rfl = 0 := by
  have := c.val_add a a a rfl rfl
  simpa using this

-- Let `p : Y ⟶ X` be a morphism of schemes and `M` a commutative topological group. The cocycle for
-- `p` given by a continuous function `φ : Y ×_X Y → M` such that `φ (a, b) + φ (b, d) = φ (a, d)`
-- for all points `a`, `b` and `d` of `Y` over the same point of `X`: its value on `a` and `b` is
-- `φ (a, b)`.
noncomputable def ofUniversal (φ : C((pullback p p : Scheme.{u}), M))
    (h : ∀ ⦃Z : Scheme.{u}⦄ (a b d : Z ⟶ Y) (h : a ≫ p = b ≫ p) (h' : b ≫ p = d ≫ p),
      φ.comp (pullback.lift a b h).base.hom + φ.comp (pullback.lift b d h').base.hom =
        φ.comp (pullback.lift a d (h.trans h')).base.hom) : ContCocycle p M where
  val a b h := φ.comp (pullback.lift a b h).base.hom
  val_comp t a b h h' := by
    rw [show pullback.lift (t ≫ a) (t ≫ b) h' = t ≫ pullback.lift a b h by ext1 <;> simp]
    rfl
  val_add a b d h₁ h₂ := h a b d h₁ h₂

-- Let `p : Y ⟶ X` and `p' : Y' ⟶ X'` form a commutative square with `g : Y' ⟶ Y` and `f : X' ⟶ X`.
-- The pullback of a cocycle for `p` is the cocycle for `p'` whose value on two points `a` and `b`
-- of `Y'` is the value of the given cocycle on `a ≫ g` and `b ≫ g`.
def comap {Y' X' : Scheme.{u}} {p' : Y' ⟶ X'} (g : Y' ⟶ Y) (f : X' ⟶ X) (w : p' ≫ f = g ≫ p) :
    ContCocycle p' M where
  val a b h := c.val (a ≫ g) (b ≫ g) (by rw [Category.assoc, Category.assoc, ← w, reassoc_of% h])
  val_comp t a b h h' := by
    rw [← c.val_comp t (a ≫ g) (b ≫ g)]
    · exact c.val_congr (Category.assoc _ _ _) (Category.assoc _ _ _) _ _
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← w, reassoc_of% h]
  val_add a b d h h' := c.val_add _ _ _ _ _

lemma ext_val {c c' : ContCocycle p M}
    (h : ∀ {Z : Scheme.{u}} (a b : Z ⟶ Y) (h : a ≫ p = b ≫ p), c.val a b h = c'.val a b h) :
    c = c' := by
  obtain ⟨v, hv, hv'⟩ := c
  obtain ⟨v', hv, hv'⟩ := c'
  have : @v = @v' := by
    funext Z a b hab
    exact h a b hab
  subst this
  rfl

lemma comap_comap {Y₁ X₁ Y₂ X₂ : Scheme.{u}} {p₁ : Y₁ ⟶ X₁} {p₂ : Y₂ ⟶ X₂} (g₁ : Y₁ ⟶ Y)
    (f₁ : X₁ ⟶ X) (w₁ : p₁ ≫ f₁ = g₁ ≫ p) (g₂ : Y₂ ⟶ Y₁) (f₂ : X₂ ⟶ X₁) (w₂ : p₂ ≫ f₂ = g₂ ≫ p₁)
    {g : Y₂ ⟶ Y} {f : X₂ ⟶ X} (w : p₂ ≫ f = g ≫ p) (hg : g₂ ≫ g₁ = g) :
    (c.comap g₁ f₁ w₁).comap g₂ f₂ w₂ = c.comap g f w := by
  apply ext_val
  intro Z a b h
  exact c.val_congr (by rw [Category.assoc, hg]) (by rw [Category.assoc, hg]) _ _

-- The image of a cocycle with values in a commutative topological group `M` under a continuous
-- homomorphism from `M` to a commutative topological group.
def map {N : Type*} [TopologicalSpace N] [AddCommGroup N] [IsTopologicalAddGroup N]
    (φ : M →ₜ+ N) : ContCocycle p N where
  val a b h := (φ : C(M, N)).comp (c.val a b h)
  val_comp t a b h h' := by rw [c.val_comp t a b h]; rfl
  val_add a b d h h' := by
    ext z
    simp [← c.val_add a b d h h']

-- Let `c` be a cocycle for a morphism of schemes `p : Y ⟶ X`. The continuous function `f` on `Y` is
-- a primitive of `c`: the value of `c` on two points `a` and `b` of `Y` over the same point of `X`
-- is `f ∘ b - f ∘ a`.
def HasPrimitive (f : C(Y, M)) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (a b : Z ⟶ Y) (h : a ≫ p = b ≫ p),
    c.val a b h = f.comp b.base.hom - f.comp a.base.hom

variable {c} in
lemma HasPrimitive.of_universal {f : C(Y, M)}
    (h : c.val (pullback.fst p p) (pullback.snd p p) pullback.condition =
      f.comp (pullback.snd p p).base.hom - f.comp (pullback.fst p p).base.hom) :
    c.HasPrimitive f := by
  intro Z a b hab
  have h1 := c.val_comp (pullback.lift a b hab) (pullback.fst p p) (pullback.snd p p)
    pullback.condition (by simpa using hab)
  have h2 : c.val a b hab = c.val (pullback.lift a b hab ≫ pullback.fst p p)
      (pullback.lift a b hab ≫ pullback.snd p p) (by simpa using hab) :=
    c.val_congr (pullback.lift_fst _ _ _).symm (pullback.lift_snd _ _ _).symm _ _
  rw [h2, h1, h]
  ext z
  have h3 : (pullback.fst p p).base.hom ((pullback.lift a b hab).base.hom z) = a.base.hom z :=
    congrArg (fun φ : Z ⟶ Y ↦ φ.base.hom z) (pullback.lift_fst a b hab)
  have h4 : (pullback.snd p p).base.hom ((pullback.lift a b hab).base.hom z) = b.base.hom z :=
    congrArg (fun φ : Z ⟶ Y ↦ φ.base.hom z) (pullback.lift_snd a b hab)
  simp only [ContinuousMap.comp_apply, ContinuousMap.sub_apply, h3, h4]

-- The cocycle is a coboundary, that is, it has a primitive.
def IsCoboundary : Prop := ∃ f : C(Y, M), c.HasPrimitive f

-- The pullback of a cocycle for `p : Y ⟶ X` along a morphism `g : T ⟶ X`, which is a cocycle for
-- the projection from `T ×_X Y` to `T`.
noncomputable def pull {T : Scheme.{u}} (g : T ⟶ X) : ContCocycle (pullback.fst g p) M :=
  c.comap (pullback.snd g p) g pullback.condition

-- The pullback of the cocycle along the morphism `g : T ⟶ X` is a coboundary.
def TrivialOn {T : Scheme.{u}} (g : T ⟶ X) : Prop := (c.pull g).IsCoboundary

-- Whether a cocycle is trivial over `g : T ⟶ X` can be checked on any fibre product of `Y` and `T`
-- over `X`.
private lemma trivialOn_iff {T : Scheme.{u}} (g : T ⟶ X) {W : Scheme.{u}} {q : W ⟶ T} {w : W ⟶ Y}
    (H : IsPullback q w g p) :
    c.TrivialOn g ↔ (c.comap w g H.w).IsCoboundary := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.comp H.isoPullback.hom.base.hom, fun Z a b h ↦ ?_⟩
    have := hf (a ≫ H.isoPullback.hom) (b ≫ H.isoPullback.hom)
      (by simpa using h)
    refine Eq.trans (c.val_congr ?_ ?_ _ _) this
    · simp
    · simp
  · rintro ⟨f, hf⟩
    refine ⟨f.comp H.isoPullback.inv.base.hom, fun Z a b h ↦ ?_⟩
    have := hf (a ≫ H.isoPullback.inv) (b ≫ H.isoPullback.inv)
      (by simpa using h)
    refine Eq.trans (c.val_congr ?_ ?_ _ _) this
    · simp
    · simp

lemma isCoboundary_iff_trivialOn_id : c.IsCoboundary ↔ c.TrivialOn (𝟙 X) := by
  rw [c.trivialOn_iff (𝟙 X) (q := p) (w := 𝟙 Y) (IsPullback.of_vert_isIso ⟨by simp⟩)]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun Z a b h ↦ (c.val_congr (Category.comp_id _) (Category.comp_id _) _ h).trans
      (hf a b h)⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun Z a b h ↦ (c.val_congr (Category.comp_id _) (Category.comp_id _) _ h).symm.trans
      (hf a b h)⟩

lemma TrivialOn.comp {T T' : Scheme.{u}} {g : T ⟶ X} (h : c.TrivialOn g) (g' : T' ⟶ T) :
    c.TrivialOn (g' ≫ g) := by
  obtain ⟨f, hf⟩ := h
  let t : pullback (g' ≫ g) p ⟶ pullback g p :=
    pullback.lift (pullback.fst _ _ ≫ g') (pullback.snd _ _) (by rw [Category.assoc,
      pullback.condition])
  refine ⟨f.comp t.base.hom, fun Z a b h ↦ ?_⟩
  have := hf (a ≫ t) (b ≫ t) (by simp [t, reassoc_of% h])
  refine Eq.trans (c.val_congr ?_ ?_ _ _) this
  · simp [t]
  · simp [t]

variable {c} in
lemma HasPrimitive.comp {Y₁ X₁ Y₂ X₂ : Scheme.{u}} {p₁ : Y₁ ⟶ X₁} {p₂ : Y₂ ⟶ X₂} {g₁ : Y₁ ⟶ Y}
    {f₁ : X₁ ⟶ X} {w₁ : p₁ ≫ f₁ = g₁ ≫ p} {g₂ : Y₂ ⟶ Y} {f₂ : X₂ ⟶ X} {w₂ : p₂ ≫ f₂ = g₂ ≫ p}
    {b : C(Y₁, M)} (hb : (c.comap g₁ f₁ w₁).HasPrimitive b) (θ : Y₂ ⟶ Y₁) (φ : X₂ ⟶ X₁)
    (hθ : θ ≫ p₁ = p₂ ≫ φ) (hg : θ ≫ g₁ = g₂) :
    (c.comap g₂ f₂ w₂).HasPrimitive (b.comp θ.base.hom) := by
  intro Z a b' h
  have := hb (a ≫ θ) (b' ≫ θ) (by rw [Category.assoc, Category.assoc, hθ, reassoc_of% h])
  refine Eq.trans (c.val_congr ?_ ?_ _ _) this
  · rw [Category.assoc, hg]
  · rw [Category.assoc, hg]

variable {c} in
-- Gluing of primitives. Let `c` be a cocycle for a morphism of schemes `p : Y ⟶ X`, and `b` a
-- function on `Y`. If the inverse images of `b` over the members of an open covering of `X` are
-- continuous and are primitives of the pullbacks of `c`, then `b` is continuous and is a primitive
-- of `c`.
lemma exists_hasPrimitive_of_cover {ι : Type*} {T : ι → Scheme.{u}} (j : ∀ i, T i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, x ∈ Set.range (j i)) (b : Y → M)
    (b' : ∀ i, C((pullback (j i) p : Scheme.{u}), M))
    (hb' : ∀ i, (c.pull (j i)).HasPrimitive (b' i))
    (h : ∀ i y, b (pullback.snd (j i) p y) = b' i y) :
    ∃ b₁ : C(Y, M), c.HasPrimitive b₁ ∧ ⇑b₁ = b := by
  have hb : Continuous b := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨i, x, hx⟩ := hj (p y)
    obtain ⟨y', -, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x y hx
    rw [← (pullback.snd (j i) p).isOpenEmbedding.continuousAt_iff]
    have : b ∘ pullback.snd (j i) p = b' i := funext (h i)
    rw [this]
    exact (b' i).continuous.continuousAt
  refine ⟨⟨b, hb⟩, fun Z a₁ a₂ ha ↦ ?_, rfl⟩
  ext z
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Z ⟶ X, x₀ = a₁ ≫ p := ⟨_, rfl⟩
  have hx₀' : x₀ = a₂ ≫ p := hx₀.trans ha
  obtain ⟨i, x, hx⟩ := hj (x₀ z)
  obtain ⟨z', -, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  let q := pullback.snd (j i) x₀
  let α₁ : pullback (j i) x₀ ⟶ pullback (j i) p :=
    pullback.lift (pullback.fst _ _) (q ≫ a₁) (by rw [pullback.condition, Category.assoc, ← hx₀])
  let α₂ : pullback (j i) x₀ ⟶ pullback (j i) p :=
    pullback.lift (pullback.fst _ _) (q ≫ a₂) (by rw [pullback.condition, Category.assoc, ← hx₀'])
  have h₁ : α₁ ≫ pullback.snd (j i) p = q ≫ a₁ := pullback.lift_snd _ _ _
  have h₂ : α₂ ≫ pullback.snd (j i) p = q ≫ a₂ := pullback.lift_snd _ _ _
  have h₃ := hb' i α₁ α₂ (by rw [pullback.lift_fst, pullback.lift_fst])
  have h₄ : (c.val a₁ a₂ ha).comp q.base.hom =
      (c.pull (j i)).val α₁ α₂ (by rw [pullback.lift_fst, pullback.lift_fst]) := by
    rw [← c.val_comp q a₁ a₂ ha (by rw [Category.assoc, Category.assoc, ha])]
    exact c.val_congr h₁.symm h₂.symm _ _
  have h₅ := congrArg (fun f : C(_, M) ↦ f z') (h₄.trans h₃)
  refine h₅.trans ?_
  have h₆ (α : pullback (j i) x₀ ⟶ pullback (j i) p) (a : Z ⟶ Y)
      (hα : α ≫ pullback.snd (j i) p = q ≫ a) : b' i (α z') = b (a (q z')) := by
    rw [← h i, ← Scheme.Hom.comp_apply, hα, Scheme.Hom.comp_apply]
  exact congrArg₂ (· - ·) (h₆ α₂ a₂ h₂) (h₆ α₁ a₁ h₁)

variable {c} in
-- If a cocycle has primitives over two open subschemes that cover the base, and these primitives
-- have the same values at the common points, the cocycle is a coboundary.
lemma isCoboundary_of_two_cover {T₁ T₂ : Scheme.{u}} (j₁ : T₁ ⟶ X) (j₂ : T₂ ⟶ X)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hj : ∀ x : X, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂)
    {b₁ : C((pullback j₁ p : Scheme.{u}), M)} {b₂ : C((pullback j₂ p : Scheme.{u}), M)}
    (hb₁ : (c.pull j₁).HasPrimitive b₁) (hb₂ : (c.pull j₂).HasPrimitive b₂)
    (h : ∀ y₁ y₂, pullback.snd j₁ p y₁ = pullback.snd j₂ p y₂ → b₁ y₁ = b₂ y₂) :
    c.IsCoboundary := by
  classical
  let T : Bool → Scheme.{u} := fun i ↦ cond i T₁ T₂
  let j : ∀ i, T i ⟶ X := fun i ↦ match i with
    | true => j₁
    | false => j₂
  have : ∀ i, IsOpenImmersion (j i) := fun i ↦ match i with
    | true => ‹IsOpenImmersion j₁›
    | false => ‹IsOpenImmersion j₂›
  let b' : ∀ i, C((pullback (j i) p : Scheme.{u}), M) := fun i ↦ match i with
    | true => b₁
    | false => b₂
  let b : Y → M := fun y ↦ if hy : y ∈ Set.range (pullback.snd j₁ p) then b₁ hy.choose else
    if hy : y ∈ Set.range (pullback.snd j₂ p) then b₂ hy.choose else 0
  have h₁ (y₁) : b (pullback.snd j₁ p y₁) = b₁ y₁ := by
    have hy : pullback.snd j₁ p y₁ ∈ Set.range (pullback.snd j₁ p) := ⟨y₁, rfl⟩
    have : hy.choose = y₁ := (pullback.snd j₁ p).isOpenEmbedding.injective hy.choose_spec
    simp only [b]
    rw [dite_eq_left hy, this]
  have h₂ (y₂) : b (pullback.snd j₂ p y₂) = b₂ y₂ := by
    by_cases hy : pullback.snd j₂ p y₂ ∈ Set.range (pullback.snd j₁ p)
    · obtain ⟨y₁, hy₁⟩ := hy
      rw [← hy₁, h₁, h _ _ hy₁]
    · have hy' : pullback.snd j₂ p y₂ ∈ Set.range (pullback.snd j₂ p) := ⟨y₂, rfl⟩
      have : hy'.choose = y₂ := (pullback.snd j₂ p).isOpenEmbedding.injective hy'.choose_spec
      simp only [b]
      rw [dite_eq_right hy, dite_eq_left hy', this]
  obtain ⟨b₀, hb₀, -⟩ := exists_hasPrimitive_of_cover (c := c) j (fun x ↦ (hj x).elim
    (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)) b b' (fun i ↦ match i with
      | true => hb₁
      | false => hb₂) (fun i ↦ match i with
      | true => h₁
      | false => h₂)
  exact ⟨b₀, hb₀⟩

variable {c} in
lemma HasPrimitive.neg_val {c' : ContCocycle p M}
    (hc : ∀ {Z : Scheme.{u}} (a b : Z ⟶ Y) (h : a ≫ p = b ≫ p), c'.val a b h = -c.val a b h)
    {b : C(Y, M)} (hb : c.HasPrimitive b) : c'.HasPrimitive (-b) := by
  intro Z a b' h
  rw [hc, hb a b' h, neg_sub]
  ext z
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.neg_apply]
  abel

end ContCocycle

end AlgebraicGeometry
