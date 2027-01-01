/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.ModularLattice
public import Mathlib.Order.PFilter
public import Mathlib.Logic.Relation
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Bounds.Basic

/-!
# Dilworth gluing of modular lattices

`ModularGlue.glue` identifies a filter of one modular lattice with an isomorphic ideal of
another. A comparison between copies factors through the overlap. This both determines the
quotient order and lets us compute mixed joins without endpoints for the filter or ideal.
-/

open Set Order OrderDual Relation

namespace ModularGlue

universe u v

variable {A B X : Type*}

/-- One inequality in either copy, transported to the common carrier. A step from $x$ to $y$
means that $x$ and $y$ are the images under the same map of some $p\le q$, in that order. -/
@[expose] public def step [LE A] [LE B] (a : A → X) (b : B → X) (x y : X) : Prop :=
  Relation.Map (· ≤ ·) a a x y ∨ Relation.Map (· ≤ ·) b b x y

section Order

variable [Lattice A] [Lattice B] {F : PFilter A} {I : Ideal B} (h : F ≃o I)

-- In either direction a change of copies goes through a matched pair.
private def rel : A ⊕ B → A ⊕ B → Prop
  | .inl x, .inl y => x ≤ y
  | .inr x, .inr y => x ≤ y
  | .inl x, .inr y => ∃ t : F, x ≤ t.val ∧ (h t).val ≤ y
  | .inr y, .inl x => ∃ t : F, y ≤ (h t).val ∧ t.val ≤ x

private lemma trans {x y z} (p : rel h x y) (q : rel h y z) : rel h x z := by
  cases x <;> cases y <;> cases z <;> simp only [rel] at p q ⊢
  · exact p.trans q
  · obtain ⟨t, r, s⟩ := q
    exact ⟨t, p.trans r, s⟩
  · obtain ⟨u, r, s⟩ := p
    obtain ⟨v, l, m⟩ := q
    exact r.trans (le_trans (show u.val ≤ v.val from h.le_iff_le.mp (s.trans l)) m)
  · obtain ⟨t, r, s⟩ := p
    exact ⟨t, r, s.trans q⟩
  · obtain ⟨t, r, s⟩ := p
    exact ⟨t, r, s.trans q⟩
  · obtain ⟨u, r, s⟩ := p
    obtain ⟨v, l, m⟩ := q
    exact r.trans (le_trans (show (h u).val ≤ (h v).val from h.monotone (s.trans l)) m)
  · obtain ⟨t, r, s⟩ := q
    exact ⟨t, p.trans r, s⟩
  · exact p.trans q

private abbrev pre : Preorder (A ⊕ B) where
  le := rel h
  le_refl x := by cases x <;> simp [rel]
  le_trans _ _ _ := trans h

private lemma presentation {A : Type u} {B : Type v} [Lattice A] [Lattice B]
    {F : PFilter A} {I : Ideal B} (h : F ≃o I) :
    ∃ (G : Type (max u v)) (po : PartialOrder G), letI := po
      ∃ (a : A ↪o G) (b : B ↪o G), (∀ x, x ∈ range a ∨ x ∈ range b) ∧
        (∀ x y, a x ≤ b y ↔ ∃ t : F, x ≤ t.val ∧ (h t).val ≤ y) ∧
        (∀ y x, b y ≤ a x ↔ ∃ t : F, y ≤ (h t).val ∧ t.val ≤ x) ∧
        (∀ x y, a x = b y ↔ ∃ t : F, t.val = x ∧ (h t).val = y) ∧
        ∀ x y, x ≤ y ↔ TransGen (step a b) x y := by
  let _ := pre h
  let G := Antisymmetrization (A ⊕ B) (· ≤ ·)
  let q : A ⊕ B → G := toAntisymmetrization (· ≤ ·)
  have cmp (x y) : q x ≤ q y ↔ rel h x y := toAntisymmetrization_le_toAntisymmetrization_iff
  let a : A ↪o G := OrderEmbedding.ofMapLEIff (fun x ↦ q (.inl x)) (fun _ _ ↦ cmp _ _)
  let b : B ↪o G := OrderEmbedding.ofMapLEIff (fun y ↦ q (.inr y)) (fun _ _ ↦ cmp _ _)
  have cv (x : G) : x ∈ range a ∨ x ∈ range b := by
    obtain ⟨s, hs⟩ : ∃ s, q s = x := ⟨_, toAntisymmetrization_ofAntisymmetrization _ x⟩
    cases s with
    | inl z => exact Or.inl ⟨z, hs⟩
    | inr z => exact Or.inr ⟨z, hs⟩
  have lr (x y) : a x ≤ b y ↔ ∃ t : F, x ≤ t.val ∧ (h t).val ≤ y := cmp (.inl x) (.inr y)
  have rl (y x) : b y ≤ a x ↔ ∃ t : F, y ≤ (h t).val ∧ t.val ≤ x := cmp (.inr y) (.inl x)
  have identify (t : F) : a t.val = b (h t).val :=
    le_antisymm ((lr _ _).mpr ⟨t, le_rfl, le_rfl⟩) ((rl _ _).mpr ⟨t, le_rfl, le_rfl⟩)
  refine ⟨G, inferInstance, a, b, cv, lr, rl, ?_, ?_⟩
  · intro x y
    constructor
    · intro e
      obtain ⟨t, xt, ty⟩ := (lr _ _).mp e.le
      have eq := le_antisymm ((identify t).le.trans ((b.monotone ty).trans e.ge)) (a.monotone xt)
      exact ⟨t, a.injective eq, b.injective ((identify t).symm.trans (eq.trans e))⟩
    · rintro ⟨t, rfl, rfl⟩
      exact identify t
  · have left {x y} (p : x ≤ y) : TransGen (step a b) (a x) (a y) :=
      .single (Or.inl ⟨x, y, p, rfl, rfl⟩)
    have right {x y} (p : x ≤ y) : TransGen (step a b) (b x) (b y) :=
      .single (Or.inr ⟨x, y, p, rfl, rfl⟩)
    intro x y
    constructor
    · intro e
      rcases cv x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases cv y with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact left (a.le_iff_le.mp e)
      · obtain ⟨t, p, s⟩ := (lr _ _).mp e
        have m := left p
        rw [identify t] at m
        exact m.trans (right s)
      · obtain ⟨t, p, s⟩ := (rl _ _).mp e
        have m := right p
        rw [← identify] at m
        exact m.trans (left s)
      · exact right (b.le_iff_le.mp e)
    · have mono : step a b ≤ (· ≤ ·) := by
        rintro _ _ (⟨p, r, hpr, rfl, rfl⟩ | ⟨p, r, hpr, rfl, rfl⟩)
        · exact a.monotone hpr
        · exact b.monotone hpr
      intro p
      simpa only [transGen_eq_self] using TransGen.mono mono x y p

end Order

section Bounds

variable [Lattice A] [Lattice B] [PartialOrder X] (a : A ↪o X) (b : B ↪o X)

-- Every comparison from the lower copy to the upper one factors through their intersection.
private def cross : Prop := ∀ x ∈ range a, ∀ y ∈ range b, x ≤ y →
  ∃ t, t ∈ range a ∧ t ∈ range b ∧ x ≤ t ∧ t ≤ y

private lemma upperJoin (up : IsUpperSet (range b)) (x y : B) :
    IsLUB {b x, b y} (b (x ⊔ y)) := by
  simp only [isLUB_iff_le_iff, upperBounds_insert, upperBounds_singleton, mem_inter_iff, mem_Ici]
  intro t
  constructor
  · exact fun h ↦ ⟨(b.monotone le_sup_left).trans h, (b.monotone le_sup_right).trans h⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨z, rfl⟩ := up hx (mem_range_self x)
    exact b.monotone (sup_le (b.le_iff_le.mp hx) (b.le_iff_le.mp hy))

-- Interpolate both comparisons before taking a join in the common ideal.
private lemma lowerJoin (cv : ∀ t, t ∈ range a ∨ t ∈ range b) (cr : cross a b)
    (closed : ∀ x y, b x ∈ range a → b y ∈ range a → b (x ⊔ y) ∈ range a) (x y : A) :
    IsLUB {a x, a y} (a (x ⊔ y)) := by
  simp only [isLUB_iff_le_iff, upperBounds_insert, upperBounds_singleton, mem_inter_iff, mem_Ici]
  intro t
  constructor
  · exact fun h ↦ ⟨(a.monotone le_sup_left).trans h, (a.monotone le_sup_right).trans h⟩
  · rintro ⟨hx, hy⟩
    have localBound {s} (hs : s ∈ range a) (h₁ : a x ≤ s) (h₂ : a y ≤ s) : a (x ⊔ y) ≤ s := by
      obtain ⟨p, rfl⟩ := hs
      exact a.monotone (sup_le (a.le_iff_le.mp h₁) (a.le_iff_le.mp h₂))
    rcases cv t with ht | ⟨z, rfl⟩
    · exact localBound ht hx hy
    obtain ⟨_, hp, ⟨p, rfl⟩, xp, pz⟩ := cr _ (mem_range_self x) _ (mem_range_self z) hx
    obtain ⟨_, hq, ⟨q, rfl⟩, yq, qz⟩ := cr _ (mem_range_self y) _ (mem_range_self z) hy
    exact (localBound (closed p q hp hq) (xp.trans (b.monotone le_sup_left))
      (yq.trans (b.monotone le_sup_right))).trans
        (b.monotone (sup_le (b.le_iff_le.mp pz) (b.le_iff_le.mp qz)))

private lemma joins (lo : IsLowerSet (range a)) (up : IsUpperSet (range b))
    (cv : ∀ t, t ∈ range a ∨ t ∈ range b) (cr : cross a b)
    (closed : ∀ x y, b x ∈ range a → b y ∈ range a → b (x ⊔ y) ∈ range a)
    (anc : (range a ∩ range b).Nonempty) (x y : X) : ∃ z, IsLUB {x, y} z := by
  have bot := lowerJoin a b cv cr closed
  have top := upperJoin b up
  have mixed (p : A) (q : B) : ∃ z, IsLUB {a p, b q} z := by
    -- Meeting an arbitrary common point with q puts a common point below q.
    obtain ⟨_, ha, ⟨r, rfl⟩⟩ := anc
    have hq : b (r ⊓ q) ≤ b q := b.monotone inf_le_right
    obtain ⟨s, hs⟩ := lo (b.monotone (inf_le_left (b := q))) ha
    have le : a s ≤ a (p ⊔ s) := a.monotone le_sup_right
    obtain ⟨w, hw⟩ := up le (show a s ∈ range b from ⟨_, hs.symm⟩)
    refine ⟨b (w ⊔ q), isLUB_iff_le_iff.mpr fun t ↦ ?_⟩
    rw [isLUB_le_iff (top w q)]
    simp only [upperBounds_insert, upperBounds_singleton, mem_inter_iff, mem_Ici, hw,
      isLUB_le_iff (bot p s), hs]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hq.trans h.2⟩, h.2⟩⟩
  rcases cv x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases cv y with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨_, bot p q⟩
  · exact mixed p q
  · rw [Set.pair_comm]
    exact mixed q p
  · exact ⟨_, top p q⟩

end Bounds

section Modularity

variable [Lattice X]

private def law (L : Set X) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x ≤ z → (x ⊔ y) ⊓ z = x ⊔ (y ⊓ z)

private lemma transfer [Lattice A] [IsModularLattice A] (a : A ↪o X)
    (s : ∀ x y, a (x ⊔ y) = a x ⊔ a y) (i : ∀ x y, a (x ⊓ y) = a x ⊓ a y) :
    law (range a) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
  rw [← s, ← i, ← i, ← s, sup_inf_assoc_of_le y (a.le_iff_le.mp h)]

private lemma upperLaw (L U : Set X) (lo : IsLowerSet L) (up : IsUpperSet U)
    (cv : ∀ x, x ∈ L ∨ x ∈ U) (lc : ∀ x ∈ L, ∀ y ∈ L, x ⊔ y ∈ L)
    (uc : ∀ x ∈ U, ∀ y ∈ U, x ⊓ y ∈ U) (anc : (L ∩ U).Nonempty) (ml : law L) (mu : law U)
    (x y z : X) (hy : y ∈ U) (le : x ≤ z) : (x ⊔ y) ⊓ z = x ⊔ (y ⊓ z) := by
  -- If the upper endpoint is in U, replace x by x ⊔ (y ⊓ w) to work entirely in U.
  have aux (w : X) (hw : w ∈ U) (h : x ≤ w) : (x ⊔ y) ⊓ w = x ⊔ (y ⊓ w) := by
    have e := mu _ (up (le_sup_right (a := x)) (uc _ hy _ hw)) _ hy _ hw (sup_le h inf_le_right)
    rwa [sup_right_comm, sup_assoc, sup_inf_self, sup_assoc, sup_idem] at e
  rcases cv z with hz | hz
  · obtain ⟨t, tl, tu⟩ := anc
    -- Interpolate above z, then intersect the identity with z inside L.
    let w := z ⊔ (y ⊓ t)
    have zw : z ≤ w := le_sup_left
    have wl : w ∈ L := lc _ hz _ (lo inf_le_right tl)
    have wu : w ∈ U := up le_sup_right (uc _ hy _ tu)
    conv_lhs => rhs; rw [← inf_eq_right.mpr zw]
    rw [← inf_assoc, aux _ wu (le.trans zw), ml _ (lo le hz) _ (lo inf_le_right wl) _ hz le,
      inf_assoc, inf_eq_right.mpr zw]
  · exact aux _ hz le

private lemma modular (L U : Set X) (lo : IsLowerSet L) (up : IsUpperSet U)
    (cv : ∀ x, x ∈ L ∨ x ∈ U) (lc : ∀ x ∈ L, ∀ y ∈ L, x ⊔ y ∈ L)
    (uc : ∀ x ∈ U, ∀ y ∈ U, x ⊓ y ∈ U) (anc : (L ∩ U).Nonempty) (ml : law L) (mu : law U) :
    IsModularLattice X := by
  have dual (S : Set X) (hs : law S) : law (X := Xᵒᵈ) S := by
    intro x hx y hy z hz h
    change (ofDual x ⊓ ofDual y) ⊔ ofDual z = ofDual x ⊓ (ofDual y ⊔ ofDual z)
    rw [sup_comm, inf_comm (ofDual x), inf_comm (ofDual x), sup_comm (ofDual y)]
    exact (hs (ofDual z) hz (ofDual y) hy (ofDual x) hx h).symm
  refine ⟨fun {x} y {z} h ↦ ?_⟩
  rcases cv y with hy | hy
  · obtain ⟨t, ht, hu⟩ := anc
    have e := upperLaw (X := Xᵒᵈ) U L (fun _ _ h ↦ up h) (fun _ _ h ↦ lo h)
      (fun v ↦ (cv v).symm) uc lc ⟨t, hu, ht⟩ (dual U mu) (dual L ml) z y x hy h
    change (z ⊓ y) ⊔ x = z ⊓ (y ⊔ x) at e
    rw [inf_comm z, sup_comm _ x, inf_comm z, sup_comm y] at e
    exact e.ge
  · exact (upperLaw L U lo up cv lc uc anc ml mu x y z hy h).le

end Modularity

-- Joins also give meets after interchanging and dualizing the two copies.
private lemma assemble [Lattice A] [Lattice B] [IsModularLattice A] [IsModularLattice B]
    [po : PartialOrder X] (a : A ↪o X) (b : B ↪o X) (lo : IsLowerSet (range a))
    (up : IsUpperSet (range b)) (cv : ∀ x, x ∈ range a ∨ x ∈ range b) (cr : cross a b)
    (ca : ∀ x y, a x ∈ range b → a y ∈ range b → a (x ⊓ y) ∈ range b)
    (cb : ∀ x y, b x ∈ range a → b y ∈ range a → b (x ⊔ y) ∈ range a)
    (anc : (range a ∩ range b).Nonempty) :
    ∃ l : Lattice X, l.toPartialOrder = po ∧ @IsModularLattice X l := by
  have dc : ∀ v, v ∈ range b.dual ∨ v ∈ range a.dual := fun v ↦ (cv v).symm
  have dr : cross b.dual a.dual := by
    intro x hx y hy h
    obtain ⟨z, l, r, s, t⟩ := cr _ hy _ hx h
    exact ⟨z, r, l, t, s⟩
  have dl : IsLowerSet (range b.dual) := fun _ _ h ↦ up h
  have du : IsUpperSet (range a.dual) := fun _ _ h ↦ lo h
  have da : (range b.dual ∩ range a.dual).Nonempty := by
    obtain ⟨z, h, k⟩ := anc
    exact ⟨z, k, h⟩
  choose sup hs using joins a b lo up cv cr cb anc
  choose inf hi using joins b.dual a.dual dl du dc dr ca da
  let l : Lattice X := Lattice.ofIsLUBofIsGLB sup inf hs hi
  let _ := l
  have sa (x y) : a (x ⊔ y) = a x ⊔ a y :=
    (lowerJoin a b cv cr cb x y).unique isLUB_pair
  have sb (x y) : b (x ⊔ y) = b x ⊔ b y := (upperJoin b up x y).unique isLUB_pair
  have ia (x y) : a (x ⊓ y) = a x ⊓ a y := by
    have e : IsGLB {a x, a y} (a (x ⊓ y)) := upperJoin a.dual du (toDual x) (toDual y)
    exact e.unique isGLB_pair
  have ib (x y) : b (x ⊓ y) = b x ⊓ b y := by
    have e : IsGLB {b x, b y} (b (x ⊓ y)) :=
      lowerJoin b.dual a.dual dc dr ca (toDual x) (toDual y)
    exact e.unique isGLB_pair
  refine ⟨l, rfl, modular _ _ lo up cv ?_ ?_ anc (transfer _ sa ia) (transfer _ sb ib)⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, sa x y⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, ib x y⟩

/-- **Dilworth gluing of modular lattices.** Let $F$ be a filter of a modular lattice $A$,
$I$ an ideal of a modular lattice $B$, and $h:F\simeq I$ an order isomorphism. Here a filter
is nonempty, upward closed and closed under binary meets. An ideal is nonempty, downward
closed and closed under binary joins. Neither needs to be principal or proper.

There is a modular lattice $G$ covered by two order embeddings $a:A\to G$ and $b:B\to G$.
The images of $x$ and $y$ coincide exactly when $x$ belongs to $F$ and $h(x)=y$. In $G$,
$u\le v$ holds exactly when a finite chain of inequalities from the two copies runs from
$u$ to $v$. A `step` is one such inequality. Every point belongs to a copy, so a one-step
chain also witnesses reflexivity.

Source: [Alan Day and Ralph Freese, *The Role of Gluing Constructions in Modular Lattice Theory*
(in The Dilworth Theorems, Birkhäuser Boston, 1990, pp. 251–260, p. 252, first two
paragraphs)][day1990gluing] (not read; unverified).

Source: Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Mathlib/Order/PFilter.lean`
(lines 40–46 and 139–141), `Mathlib/Order/Ideal.lean` (lines 61–69 and 338–341),
`Mathlib/Order/Hom/Basic.lean` (lines 102–105), `Mathlib/Logic/Relation.lean` (lines 32–33)
and `Mathlib/Order/ModularLattice.lean` (lines 162–176), for the order conventions and
`sup_inf_assoc_of_le`. -/
public theorem glue {A : Type u} {B : Type v} [Lattice A] [Lattice B]
    [IsModularLattice A] [IsModularLattice B] {F : PFilter A} {I : Ideal B} (h : F ≃o I) :
    ∃ (G : Type (max u v)) (l : Lattice G), letI := l
      ∃ (a : A ↪o G) (b : B ↪o G), (∀ x, x ∈ range a ∨ x ∈ range b) ∧
        (∀ x y, a x = b y ↔ ∃ t : F, t.val = x ∧ (h t).val = y) ∧
        (∀ x y, x ≤ y ↔ TransGen (step a b) x y) ∧ IsModularLattice G := by
  obtain ⟨G, po, a, b, cv, lr, rl, overlap, chain⟩ := presentation h
  let _ := po
  have ar (x) : a x ∈ range b ↔ x ∈ F := by
    constructor
    · rintro ⟨y, e⟩
      obtain ⟨t, rfl, _⟩ := (overlap _ _).mp e.symm
      exact t.property
    · intro hx
      exact ⟨_, ((overlap _ _).mpr ⟨⟨x, hx⟩, rfl, rfl⟩).symm⟩
  have br (y) : b y ∈ range a ↔ y ∈ I := by
    constructor
    · rintro ⟨x, e⟩
      obtain ⟨t, _, rfl⟩ := (overlap _ _).mp e
      exact (h t).property
    · intro hy
      obtain ⟨t, ht⟩ := h.surjective ⟨y, hy⟩
      exact ⟨_, (overlap _ _).mpr ⟨t, rfl, congrArg Subtype.val ht⟩⟩
  have lo : IsLowerSet (range a) := by
    rintro _ y e ⟨x, rfl⟩
    rcases cv y with hy | ⟨j, rfl⟩
    · exact hy
    obtain ⟨t, l, _⟩ := (rl _ _).mp e
    exact (br _).mpr (I.lower l (h t).property)
  have up : IsUpperSet (range b) := by
    rintro _ y e ⟨x, rfl⟩
    rcases cv y with ⟨j, rfl⟩ | hy
    · obtain ⟨t, _, l⟩ := (rl _ _).mp e
      exact (ar _).mpr (PFilter.mem_of_le l t.property)
    · exact hy
  have cr : cross a b := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    obtain ⟨t, p, r⟩ := (lr _ _).mp e
    have eq : a t.val = b (h t).val := (overlap _ _).mpr ⟨t, rfl, rfl⟩
    exact ⟨_, mem_range_self t.val, (ar _).mpr t.property, a.monotone p,
      eq.le.trans (b.monotone r)⟩
  obtain ⟨t, ht⟩ := F.nonempty
  obtain ⟨l, eq, modu⟩ := assemble a b lo up cv cr
    (fun x y p r ↦ (ar _).mpr (PFilter.inf_mem ((ar x).mp p) ((ar y).mp r)))
    (fun x y p r ↦ (br _).mpr (Ideal.sup_mem ((br x).mp p) ((br y).mp r)))
    ⟨_, mem_range_self t, (ar t).mpr ht⟩
  change l.toPartialOrder = po at eq
  subst po
  exact ⟨G, l, a, b, cv, overlap, chain, modu⟩

end ModularGlue
