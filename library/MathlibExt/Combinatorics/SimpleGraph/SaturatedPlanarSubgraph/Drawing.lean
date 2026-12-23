/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Combinatorics.SimpleGraph.SaturatedPlanarSubgraph.Bipyramid

/-!
# A straight-line drawing of the bipyramid over a cycle

One vertex of the cycle is placed at `(-2, 0)` and the others, in order, at `(0, 0), …, (0, l - 2)`.
The two apices are placed at `(-1, 1 / 4)`, inside the triangle of `(-2, 0)`, `(0, 0)` and
`(0, l - 2)`, and at `(1, -1)`. Two edges of this drawing meet only in common ends, so the bipyramid
is planar in the sense of `SimpleGraph.IsPlanar` (`bipyramidGraph_isPlanar`), and so is the complete
graph on four vertices, which it contains (`isPlanar_top_four`).
-/

@[expose] public section

open scoped SimpleGraph

namespace MathlibExt.GraphTheory.SaturatedPlanarSubgraph

/-- The edges of the drawing of a bipyramid. The equator is the point `(-2, 0)` followed by the
points `(0, 0), …, (0, M)`, and the apices are `(-1, 1 / 4)` and `(1, -1)`. -/
inductive DrawnEdge : Type
  /-- The edge from `(0, i)` to `(0, i + 1)`. -/
  | path (i : ℕ)
  /-- The edge from `(0, i)` to the apex `(-1, 1 / 4)`. -/
  | left (i : ℕ)
  /-- The edge from `(0, i)` to the apex `(1, -1)`. -/
  | right (i : ℕ)
  /-- The edge from `(-2, 0)` to `(0, 0)`. -/
  | low
  /-- The edge from `(-2, 0)` to `(0, M)`. -/
  | high
  /-- The edge from `(-2, 0)` to the apex `(-1, 1 / 4)`. -/
  | toLeft
  /-- The edge from `(-2, 0)` to the apex `(1, -1)`. -/
  | toRight

namespace DrawnEdge

/-- The points of a drawn edge, by equations and inequalities between the coordinates. The indices
are at most `M`. -/
def On (M : ℕ) (x y : ℝ) : DrawnEdge → Prop
  | path i => i + 1 ≤ M ∧ x = 0 ∧ i ≤ y ∧ y ≤ i + 1
  | left i => i ≤ M ∧ -1 ≤ x ∧ x ≤ 0 ∧ y = i + (i - 1 / 4) * x
  | right i => i ≤ M ∧ 0 ≤ x ∧ x ≤ 1 ∧ y = i - (i + 1) * x
  | low => -2 ≤ x ∧ x ≤ 0 ∧ y = 0
  | high => -2 ≤ x ∧ x ≤ 0 ∧ y = M * (1 + x / 2)
  | toLeft => -2 ≤ x ∧ x ≤ -1 ∧ y = (x + 2) / 4
  | toRight => -2 ≤ x ∧ x ≤ 1 ∧ y = -(x + 2) / 3

/-- The two ends of a drawn edge. -/
noncomputable def ends (M : ℕ) : DrawnEdge → Set (ℝ × ℝ)
  | path i => {(0, (i : ℝ)), (0, (i : ℝ) + 1)}
  | left i => {(0, (i : ℝ)), (-1, 1 / 4)}
  | right i => {(0, (i : ℝ)), (1, -1)}
  | low => {(-2, 0), (0, 0)}
  | high => {(-2, 0), (0, (M : ℝ))}
  | toLeft => {(-2, 0), (-1, 1 / 4)}
  | toRight => {(-2, 0), (1, -1)}

/-- A common point of two different drawn edges is an end of the first. -/
lemma mem_ends_of_on {M : ℕ} (hM : 1 ≤ M) {x y : ℝ} {e e' : DrawnEdge} (hne : e ≠ e')
    (he : e.On M x y) (he' : e'.On M x y) : (x, y) ∈ e.ends M := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  cases e with
  | path i =>
    obtain ⟨hi, rfl, h1, h2⟩ := he
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have key : y = i ∨ y = i + 1 := by
      cases e' with
      | path j =>
        obtain ⟨-, -, h3, h4⟩ := he'
        have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
          right; linarith
        · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
          left; linarith
      | left j =>
        obtain ⟨-, -, -, h⟩ := he'
        have hy : y = j := by rw [h]; ring
        subst hy
        have h1' : i ≤ j := by exact_mod_cast h1
        have h2' : j ≤ i + 1 := by exact_mod_cast h2
        rcases (by omega : j = i ∨ j = i + 1) with rfl | rfl
        · exact Or.inl rfl
        · right; push_cast; rfl
      | right j =>
        obtain ⟨-, -, -, h⟩ := he'
        have hy : y = j := by rw [h]; ring
        subst hy
        have h1' : i ≤ j := by exact_mod_cast h1
        have h2' : j ≤ i + 1 := by exact_mod_cast h2
        rcases (by omega : j = i ∨ j = i + 1) with rfl | rfl
        · exact Or.inl rfl
        · right; push_cast; rfl
      | low => obtain ⟨-, -, h⟩ := he'; left; linarith
      | high =>
        obtain ⟨-, -, h⟩ := he'
        have : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
        right; linarith
      | toLeft => obtain ⟨-, h, -⟩ := he'; norm_num at h
      | toRight => obtain ⟨-, -, h⟩ := he'; norm_num at h; linarith
    rcases key with rfl | rfl <;> simp [ends]
  | left i =>
    obtain ⟨hi, h1, h2, hy⟩ := he
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have hiM : (i : ℝ) ≤ M := by exact_mod_cast hi
    have key : x = 0 ∨ x = -1 := by
      cases e' with
      | path j => exact Or.inl he'.2.1
      | left j =>
        obtain ⟨-, -, -, h⟩ := he'
        have hij : (i : ℝ) - j ≠ 0 :=
          sub_ne_zero.2 fun h ↦ hne (by rw [Nat.cast_injective h])
        have : ((i : ℝ) - j) * (1 + x) = 0 := by linear_combination h - hy
        right; linarith [(mul_eq_zero.1 this).resolve_left hij]
      | right j => exact Or.inl (le_antisymm h2 he'.2.1)
      | low =>
        obtain ⟨-, -, h⟩ := he'
        left; nlinarith [mul_nonneg hi0 (by linarith : 0 ≤ 1 + x)]
      | high =>
        obtain ⟨-, -, h⟩ := he'
        left
        nlinarith [mul_nonneg (sub_nonneg.2 hiM) (by linarith : 0 ≤ 1 + x),
          mul_nonneg (sub_nonneg.2 hM') (neg_nonneg.2 h2)]
      | toLeft => exact Or.inr (le_antisymm he'.2.1 h1)
      | toRight =>
        obtain ⟨-, -, h⟩ := he'
        nlinarith [mul_nonneg hi0 (by linarith : 0 ≤ 1 + x)]
    rcases key with rfl | rfl
    · left; simp [hy]
    · right; simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]; rw [hy]; ring
  | right i =>
    obtain ⟨hi, h1, h2, hy⟩ := he
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have key : x = 0 ∨ x = 1 := by
      cases e' with
      | path j => exact Or.inl he'.2.1
      | left j => exact Or.inl (le_antisymm he'.2.2.1 h1)
      | right j =>
        obtain ⟨-, -, -, h⟩ := he'
        have hij : (i : ℝ) - j ≠ 0 :=
          sub_ne_zero.2 fun h ↦ hne (by rw [Nat.cast_injective h])
        have : ((i : ℝ) - j) * (1 - x) = 0 := by linear_combination h - hy
        right; linarith [(mul_eq_zero.1 this).resolve_left hij]
      | low => exact Or.inl (le_antisymm he'.2.1 h1)
      | high => exact Or.inl (le_antisymm he'.2.1 h1)
      | toLeft => linarith [he'.2.1]
      | toRight =>
        obtain ⟨-, -, h⟩ := he'
        right; nlinarith [mul_nonneg hi0 (sub_nonneg.2 h2)]
    rcases key with rfl | rfl
    · left; simp [hy]
    · right; simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]; rw [hy]; ring
  | low =>
    obtain ⟨h1, h2, rfl⟩ := he
    have key : x = -2 ∨ x = 0 := by
      cases e' with
      | path j => exact Or.inr he'.2.1
      | left j =>
        obtain ⟨-, h3, -, h⟩ := he'
        right; nlinarith [mul_nonneg (j.cast_nonneg : (0 : ℝ) ≤ j) (by linarith : 0 ≤ 1 + x)]
      | right j => exact Or.inr (le_antisymm h2 he'.2.1)
      | low => exact absurd rfl hne
      | high => obtain ⟨-, -, h⟩ := he'; left; nlinarith
      | toLeft => obtain ⟨-, -, h⟩ := he'; left; linarith
      | toRight => obtain ⟨-, -, h⟩ := he'; left; linarith
    rcases key with rfl | rfl <;> simp [ends]
  | high =>
    obtain ⟨h1, h2, hy⟩ := he
    have key : x = -2 ∨ x = 0 := by
      cases e' with
      | path j => exact Or.inr he'.2.1
      | left j =>
        obtain ⟨hj, h3, -, h⟩ := he'
        have hjM : (j : ℝ) ≤ M := by exact_mod_cast hj
        right
        nlinarith [mul_nonneg (sub_nonneg.2 hjM) (by linarith : 0 ≤ 1 + x),
          mul_nonneg (sub_nonneg.2 hM') (neg_nonneg.2 h2)]
      | right j => exact Or.inr (le_antisymm h2 he'.2.1)
      | low => obtain ⟨-, -, h⟩ := he'; left; nlinarith
      | high => exact absurd rfl hne
      | toLeft => obtain ⟨-, -, h⟩ := he'; left; nlinarith
      | toRight => obtain ⟨-, -, h⟩ := he'; left; nlinarith
    rcases key with rfl | rfl <;> simp [ends, hy]
  | toLeft =>
    obtain ⟨h1, h2, rfl⟩ := he
    have key : x = -2 ∨ x = -1 := by
      cases e' with
      | path j => linarith [he'.2.1]
      | left j => exact Or.inr (le_antisymm h2 he'.2.1)
      | right j => linarith [he'.2.1]
      | low => obtain ⟨-, -, h⟩ := he'; left; linarith
      | high => obtain ⟨-, -, h⟩ := he'; left; nlinarith
      | toLeft => exact absurd rfl hne
      | toRight => obtain ⟨-, -, h⟩ := he'; left; linarith
    rcases key with rfl | rfl <;> norm_num [ends]
  | toRight =>
    obtain ⟨h1, h2, rfl⟩ := he
    have key : x = -2 ∨ x = 1 := by
      cases e' with
      | path j =>
        obtain ⟨-, rfl, h, -⟩ := he'
        linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      | left j =>
        obtain ⟨-, h3, h4, h⟩ := he'
        nlinarith [mul_nonneg (j.cast_nonneg : (0 : ℝ) ≤ j) (by linarith : 0 ≤ 1 + x)]
      | right j =>
        obtain ⟨-, -, -, h⟩ := he'
        right; nlinarith [mul_nonneg (j.cast_nonneg : (0 : ℝ) ≤ j) (sub_nonneg.2 h2)]
      | low => obtain ⟨-, -, h⟩ := he'; left; linarith
      | high => obtain ⟨-, -, h⟩ := he'; left; nlinarith
      | toLeft => obtain ⟨-, -, h⟩ := he'; left; linarith
      | toRight => exact absurd rfl hne
    rcases key with rfl | rfl <;> norm_num [ends]

end DrawnEdge

/-- The positions of the vertices of a bipyramid in the plane. -/
noncomputable def bipyramidPoint (l : ℕ) : Fin l ⊕ Bool → ℝ × ℝ
  | .inl i => if (i : ℕ) = 0 then (-2, 0) else (0, ((i - 1 : ℕ) : ℝ))
  | .inr false => (-1, 1 / 4)
  | .inr true => (1, -1)

lemma bipyramidPoint_injective (l : ℕ) : Function.Injective (bipyramidPoint l) := by
  rintro (i | b) (j | c) h
  · by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · exact congrArg _ (Fin.ext (hi.trans hj.symm))
    · simp [bipyramidPoint, hi, hj] at h
    · simp [bipyramidPoint, hi, hj] at h
    · simp only [bipyramidPoint, hi, hj, ite_false, Prod.mk.injEq, true_and, Nat.cast_inj] at h
      exact congrArg _ (Fin.ext (by omega))
  · by_cases hi : (i : ℕ) = 0 <;> cases c <;> norm_num [bipyramidPoint, hi] at h
  · by_cases hj : (j : ℕ) = 0 <;> cases b <;> norm_num [bipyramidPoint, hj] at h
  · cases b <;> cases c
    · rfl
    · norm_num [bipyramidPoint] at h
    · norm_num [bipyramidPoint] at h
    · rfl

lemma segment_symm (a b : ℝ × ℝ) : SimpleGraph.Segment a b = SimpleGraph.Segment b a := by
  have : ∀ a b : ℝ × ℝ, SimpleGraph.Segment a b ⊆ SimpleGraph.Segment b a := by
    rintro a b p ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact (this a b).antisymm (this b a)

/-- Adjacent vertices of a cycle are consecutive, or are its first and its last vertex. -/
lemma cycleGraph_adj_cases {l : ℕ} {i j : Fin l} (h : (SimpleGraph.cycleGraph l).Adj i j) :
    (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = l) ∨
      ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = l) := by
  have key : ∀ a b : Fin l, (a - b).val = 1 →
      (a : ℕ) = b + 1 ∨ ((a : ℕ) = 0 ∧ (b : ℕ) + 1 = l) := by
    intro a b hab
    have := a.isLt
    have := b.isLt
    rcases le_or_gt b a with h | h
    · rw [Fin.coe_sub_iff_le.2 h] at hab
      have : (b : ℕ) ≤ a := h
      omega
    · rw [Fin.coe_sub_iff_lt.2 h] at hab
      omega
  rcases SimpleGraph.cycleGraph_adj'.1 h with h | h
  · rcases key _ _ h with h | h <;> simp [h]
  · rcases key _ _ h with h | h <;> simp [h]

/-- Every edge of a bipyramid is drawn as one of the segments of `DrawnEdge`. -/
lemma exists_drawnEdge {l : ℕ} (hl : 3 ≤ l) {v w : Fin l ⊕ Bool}
    (h : (bipyramidGraph l).Adj v w) :
    ∃ e : DrawnEdge, e.ends (l - 2) = {bipyramidPoint l v, bipyramidPoint l w} ∧
      ∀ p ∈ SimpleGraph.Segment (bipyramidPoint l v) (bipyramidPoint l w),
        e.On (l - 2) p.1 p.2 := by
  have swap : ∀ {v w : Fin l ⊕ Bool},
      (∃ e : DrawnEdge, e.ends (l - 2) = {bipyramidPoint l v, bipyramidPoint l w} ∧
        ∀ p ∈ SimpleGraph.Segment (bipyramidPoint l v) (bipyramidPoint l w),
          e.On (l - 2) p.1 p.2) →
      ∃ e : DrawnEdge, e.ends (l - 2) = {bipyramidPoint l w, bipyramidPoint l v} ∧
        ∀ p ∈ SimpleGraph.Segment (bipyramidPoint l w) (bipyramidPoint l v),
          e.On (l - 2) p.1 p.2 := by
    rintro v w ⟨e, he, hp⟩
    exact ⟨e, by rw [he, Set.pair_comm], by rwa [segment_symm]⟩
  have next : ∀ i j : Fin l, (j : ℕ) = i + 1 →
      ∃ e : DrawnEdge, e.ends (l - 2) = {bipyramidPoint l (.inl i), bipyramidPoint l (.inl j)} ∧
        ∀ p ∈ SimpleGraph.Segment (bipyramidPoint l (.inl i)) (bipyramidPoint l (.inl j)),
          e.On (l - 2) p.1 p.2 := by
    intro i j hij
    have hj := j.isLt
    by_cases hi : (i : ℕ) = 0
    · refine ⟨.low, by simp [DrawnEdge.ends, bipyramidPoint, hij, hi], ?_⟩
      rintro p ⟨t, h0, h1, hx, hy⟩
      simp only [bipyramidPoint, hij, hi, ite_true] at hx hy
      norm_num at hx hy
      exact ⟨by linarith, by linarith, hy⟩
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨i - 1, by omega⟩
      refine ⟨.path k, by simp [DrawnEdge.ends, bipyramidPoint, hij, hk], ?_⟩
      rintro p ⟨t, h0, h1, hx, hy⟩
      simp only [bipyramidPoint, hij, hk] at hx hy
      norm_num at hx hy
      exact ⟨by omega, hx, by linarith, by linarith⟩
  have last : ∀ i j : Fin l, (i : ℕ) = 0 → (j : ℕ) + 1 = l →
      ∃ e : DrawnEdge, e.ends (l - 2) = {bipyramidPoint l (.inl i), bipyramidPoint l (.inl j)} ∧
        ∀ p ∈ SimpleGraph.Segment (bipyramidPoint l (.inl i)) (bipyramidPoint l (.inl j)),
          e.On (l - 2) p.1 p.2 := by
    intro i j hi hj
    have hj0 : (j : ℕ) ≠ 0 := by omega
    have hj1 : (j : ℕ) - 1 = l - 2 := by omega
    refine ⟨.high, by simp [DrawnEdge.ends, bipyramidPoint, hi, hj0, hj1], ?_⟩
    rintro p ⟨t, h0, h1, hx, hy⟩
    simp only [bipyramidPoint, hi, hj0, hj1, ite_true, ite_false] at hx hy
    norm_num at hx hy
    exact ⟨by linarith, by linarith, by rw [hy, hx]; ring⟩
  have apex : ∀ (i : Fin l) (b : Bool),
      ∃ e : DrawnEdge, e.ends (l - 2) = {bipyramidPoint l (.inl i), bipyramidPoint l (.inr b)} ∧
        ∀ p ∈ SimpleGraph.Segment (bipyramidPoint l (.inl i)) (bipyramidPoint l (.inr b)),
          e.On (l - 2) p.1 p.2 := by
    intro i b
    have hi' := i.isLt
    by_cases hi : (i : ℕ) = 0
    · cases b
      · refine ⟨.toLeft, by simp [DrawnEdge.ends, bipyramidPoint, hi], ?_⟩
        rintro p ⟨t, h0, h1, hx, hy⟩
        simp only [bipyramidPoint, hi, ite_true] at hx hy
        exact ⟨by linarith, by linarith, by rw [hy, hx]; ring⟩
      · refine ⟨.toRight, by simp [DrawnEdge.ends, bipyramidPoint, hi], ?_⟩
        rintro p ⟨t, h0, h1, hx, hy⟩
        simp only [bipyramidPoint, hi, ite_true] at hx hy
        exact ⟨by linarith, by linarith, by rw [hy, hx]; ring⟩
    · cases b
      · refine ⟨.left (i - 1), by simp [DrawnEdge.ends, bipyramidPoint, hi], ?_⟩
        rintro p ⟨t, h0, h1, hx, hy⟩
        simp only [bipyramidPoint, hi, ite_false] at hx hy
        exact ⟨by omega, by linarith, by linarith, by rw [hy, hx]; ring⟩
      · refine ⟨.right (i - 1), by simp [DrawnEdge.ends, bipyramidPoint, hi], ?_⟩
        rintro p ⟨t, h0, h1, hx, hy⟩
        simp only [bipyramidPoint, hi, ite_false] at hx hy
        exact ⟨by omega, by linarith, by linarith, by rw [hy, hx]; ring⟩
  rcases v with i | b <;> rcases w with j | c
  · rcases cycleGraph_adj_cases h with h | h | h | h
    · exact next i j h
    · exact swap (next j i h)
    · exact last i j h.1 h.2
    · exact swap (last j i h.1 h.2)
  · exact apex i c
  · exact swap (apex j b)
  · exact h.elim

/-- The bipyramid over a cycle with at least three vertices is planar. -/
theorem bipyramidGraph_isPlanar {l : ℕ} (hl : 3 ≤ l) : (bipyramidGraph l).IsPlanar := by
  have hinj := bipyramidPoint_injective l
  refine Or.inr ⟨bipyramidPoint l, hinj, fun v w h ↦ hinj.ne h.ne, ?_⟩
  rintro v w x y hvw hxy hne p ⟨hp, hp'⟩
  obtain ⟨e, he, hon⟩ := exists_drawnEdge hl hvw
  obtain ⟨e', he', hon'⟩ := exists_drawnEdge hl hxy
  have hee' : e ≠ e' := by
    rintro rfl
    apply hne
    apply hinj.image_injective
    rw [Set.image_pair, Set.image_pair, ← he, ← he']
  have hM : 1 ≤ l - 2 := by omega
  rw [← he, ← he']
  exact ⟨DrawnEdge.mem_ends_of_on hM hee' (hon p hp) (hon' p hp'),
    DrawnEdge.mem_ends_of_on hM hee'.symm (hon' p hp') (hon p hp)⟩

/-- A graph with a copy in a planar graph is planar. -/
theorem isPlanar_of_isContained {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G ⊑ H) (hH : H.IsPlanar) : G.IsPlanar := by
  obtain ⟨g⟩ := h
  rcases hH with hW | ⟨f, hf, -, hcross⟩
  · exact Or.inl fun ⟨v⟩ ↦ hW ⟨g v⟩
  · refine Or.inr ⟨fun v ↦ f (g v), hf.comp g.injective,
      fun v w h ↦ (hf.comp g.injective).ne h.ne, ?_⟩
    intro v w x y hvw hxy hne
    refine hcross (g.toHom.map_adj hvw) (g.toHom.map_adj hxy) fun h ↦ hne ?_
    apply g.injective.image_injective
    rw [Set.image_pair, Set.image_pair]
    exact h

/-- The complete graph on four vertices is planar: it is contained in the bipyramid over a
triangle. -/
theorem isPlanar_top_four : (⊤ : SimpleGraph (Fin 4)).IsPlanar := by
  refine isPlanar_of_isContained ?_ (bipyramidGraph_isPlanar le_rfl)
  let f : Fin 4 → Fin 3 ⊕ Bool := ![.inl 0, .inl 1, .inl 2, .inr true]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    have hij : i ≠ j := by simpa using hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact trivial
        | simp [f, SimpleGraph.cycleGraph_three_eq_top]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f]

end MathlibExt.GraphTheory.SaturatedPlanarSubgraph
