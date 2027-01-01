/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ShakashakaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Membership of Shakashaka in NP

The certificate is a table of cell options. The lines on which `x`, `y`, `x + y` or `x - y` is an
integer cut the plane into faces, and a point is in the white interior exactly when every face
with that point in its closure is white. Points with coordinates in quarters meet every face near
the board, and the sides of a white component that is a rectangle lie on the lines. So the
verifier tests the geometric condition by bounded searches over natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Shakashaka

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open scoped Topology

private abbrev Board := ShakashakaInstance
private abbrev Plane := ℝ × ℝ
private abbrev Pos := ℕ × ℕ

/-! ### Faces of the arrangement of lines -/

-- Every integer weakly on one side of `x` is weakly on that side of `y`.
private def Near (x y : ℝ) : Prop := ∀ n : ℤ, (n ≤ x → n ≤ y) ∧ (x ≤ n → y ≤ n)

private theorem Near.lt {x y : ℝ} (h : Near x y) (n : ℤ) : (n < y → n < x) ∧ (y < n → x < n) :=
  ⟨fun k => not_le.mp fun e => k.not_ge ((h n).2 e),
    fun k => not_le.mp fun e => k.not_ge ((h n).1 e)⟩

private theorem Near.symm {x y : ℝ} (h : Near x y) (hy : ∀ n : ℤ, y ≠ n) : Near y x := fun n =>
  ⟨fun e => ((h.lt n).1 (e.lt_of_ne' (hy n))).le, fun e => ((h.lt n).2 (e.lt_of_ne (hy n))).le⟩

private theorem Near.segment {x y a b : ℝ} (h : Near x y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : Near (a * y + b * x) x := by
  obtain rfl : a = 1 - b := by linarith
  intro n
  constructor <;> intro e <;> by_contra! k
  · nlinarith [(h n).2 k.le]
  · nlinarith [(h n).1 k.le]

-- `q` is in the closure of the face of `z`.
private def Adj (z q : Plane) : Prop :=
  Near z.1 q.1 ∧ Near z.2 q.2 ∧ Near (z.1 + z.2) (q.1 + q.2) ∧ Near (z.1 - z.2) (q.1 - q.2)

private theorem Adj.refl (z : Plane) : Adj z z := by simp [Adj, Near]

private theorem Adj.trans {z q w : Plane} (h : Adj z q) (k : Adj q w) : Adj z w :=
  have e {x y z : ℝ} (h : Near x y) (k : Near y z) : Near x z :=
    fun n => ⟨(k n).1 ∘ (h n).1, (k n).2 ∘ (h n).2⟩
  ⟨e h.1 k.1, e h.2.1 k.2.1, e h.2.2.1 k.2.2.1, e h.2.2.2 k.2.2.2⟩

private theorem adj_nhds (q : Plane) : ∀ᶠ z in 𝓝 q, Adj z q := by
  have h (f : Plane → ℝ) (hf : Continuous f) : ∀ᶠ z in 𝓝 q, Near (f z) (f q) := by
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const (Int.lt_floor_add_one (f q)),
      continuousAt_const.eventually_lt hf.continuousAt
        (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (f q)))] with z h k n
    refine ⟨fun e => Int.le_floor.mp ?_, fun e => Int.ceil_le.mp ?_⟩
    · exact Int.lt_add_one_iff.mp (by exact_mod_cast e.trans_lt h)
    · exact Int.sub_one_lt_iff.mp (by exact_mod_cast k.trans_le e)
  exact (h _ continuous_fst).and ((h _ continuous_snd).and
    ((h _ (by fun_prop)).and (h _ (by fun_prop))))

private theorem mem_interior_iff {W : Set Plane} (hW : ∀ z q, Adj z q → z ∈ W → q ∈ W) {q : Plane} :
    q ∈ interior W ↔ ∀ z, Adj z q → z ∈ W := by
  refine ⟨fun hq z hz => ?_, fun h => mem_interior_iff_mem_nhds.mpr ((adj_nhds q).mono h)⟩
  by_contra hn
  have h : openSegment ℝ q z ⊆ Wᶜ := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩ hy
    refine hn (hW _ _ ⟨hz.1.segment ha hb hab, hz.2.1.segment ha hb hab, ?_, ?_⟩ hy)
    · convert hz.2.2.1.segment ha hb hab using 1
      simp; ring
    · convert hz.2.2.2.segment ha hb hab using 1
      simp; ring
  have := closure_mono h (segment_subset_closure_openSegment (left_mem_segment ℝ q z))
  rw [closure_compl] at this
  exact this hq

/-! ### Sample points -/

private def square (l r : ℝ) : Set Plane := {z | l ≤ z.1 ∧ z.1 ≤ r ∧ l ≤ z.2 ∧ z.2 ≤ r}

private theorem Adj.mem_square {S : ℕ} (hS : 0 < S) {z q : Plane} (h : Adj z q)
    (hq : q ∈ square 0 S) : z ∈ square (-S) (2 * S) := by
  have hS : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have k (n : ℤ) := And.intro (h.1.lt n) (h.2.1.lt n)
  have k₁ := k (-1)
  have k₂ := k (S + 1)
  push_cast at k₁ k₂
  simp only [square, Set.mem_ofPred_eq] at hq ⊢
  grind

-- The sample points have coordinates in quarters, shifted by `S`.
private def grid (S : ℕ) : List Pos := List.range (12 * S + 4) ×ˢ List.range (12 * S + 4)

private theorem mem_grid {S : ℕ} {q : Pos} :
    q ∈ grid S ↔ q.1 < 12 * S + 4 ∧ q.2 < 12 * S + 4 := by
  cases q; simp [grid]

private noncomputable def pt (S : ℕ) (q : Pos) : Plane := ((q.1 : ℝ) / 4 - S, (q.2 : ℝ) / 4 - S)

private theorem sample {S : ℕ} {z : Plane} (h : z ∈ square (-S) (2 * S)) :
    ∃ q ∈ grid S, Adj z (pt S q) ∧ Adj (pt S q) z := by
  have base {x : ℝ} (h : -S ≤ x) (k : x ≤ 2 * S) :
      ∃ (a : ℕ) (u : ℝ), a ≤ 3 * S ∧ x = a - S + u ∧ 0 ≤ u ∧ u < 1 := by
    have h' := Nat.floor_le (show 0 ≤ x + S by linarith)
    exact ⟨⌊x + S⌋₊, x + S - ⌊x + S⌋₊, by exact_mod_cast h'.trans (show x + S ≤ 3 * S by linarith),
      by ring, by linarith, by linarith [Nat.lt_floor_add_one (x + S)]⟩
  obtain ⟨a, u, ha, hx, hu, hu'⟩ := base h.1 h.2.1
  obtain ⟨b, v, hb, hy, hv, hv'⟩ := base h.2.2.1 h.2.2.2
  obtain ⟨s, t, hs, ht, h⟩ : ∃ s t : ℕ, s < 4 ∧ t < 4 ∧ (u = 0 ∧ s = 0 ∨ 0 < u ∧ 0 < s) ∧
      (v = 0 ∧ t = 0 ∨ 0 < v ∧ 0 < t) ∧
      (u + v < 1 ∧ s + t < 4 ∨ u + v = 1 ∧ s + t = 4 ∨ 1 < u + v ∧ 4 < s + t) ∧
      (u < v ∧ s < t ∨ u = v ∧ s = t ∨ v < u ∧ t < s) := by
    rcases hu.eq_or_lt with rfl | h₁ <;> rcases hv.eq_or_lt with rfl | h₂
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, 2, by simp [*]⟩
    · exact ⟨2, 0, by simp [*]⟩
    · rcases lt_trichotomy (u + v) 1 with h | h | h <;> rcases lt_trichotomy u v with k | rfl | k
      exacts [⟨1, 2, by simp [*]⟩, ⟨1, 1, by simp [*]⟩, ⟨2, 1, by simp [*]⟩,
        ⟨1, 3, by simp [*]⟩, ⟨2, 2, by simp [*]⟩, ⟨3, 1, by simp [*]⟩,
        ⟨2, 3, by simp [*]⟩, ⟨3, 3, by simp [*]⟩, ⟨3, 2, by simp [*]⟩]
  refine ⟨(4 * a + s, 4 * b + t), mem_grid.mpr ⟨by omega, by omega⟩, ?_⟩
  simp only [← Nat.cast_lt (α := ℝ), ← Nat.cast_inj (R := ℝ)] at hs ht h
  simp only [Adj, pt, hx, hy]
  push_cast at hs ht h ⊢
  obtain ⟨hx', hy', hp, hm⟩ := h
  -- Equal numbers and two points of an open unit interval with integer ends.
  have mid (n : ℤ) {x y : ℝ} (h : x = y ∨ (n < x ∧ x < n + 1) ∧ n < y ∧ y < n + 1) :
      Near x y ∧ Near y x := by
    have e {x y : ℝ} (h : n < x ∧ x < n + 1) (k : n < y ∧ y < n + 1) : Near x y := by
      refine fun m => ⟨fun e => le_trans ?_ k.1.le, fun e => k.2.le.trans ?_⟩
      · exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast e.trans_lt h.2)
      · exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast h.1.trans_le e)
    obtain rfl | h := h
    · exact ⟨fun _ => ⟨id, id⟩, fun _ => ⟨id, id⟩⟩
    · exact ⟨e h.1 h.2, e h.2 h.1⟩
  suffices h : (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) from
    ⟨⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1⟩, h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.2⟩
  refine ⟨mid (a - S) (by push_cast; grind), mid (b - S) (by push_cast; grind), ?_, ?_⟩
  · rcases hp with h | h | h
    · exact mid (a + b - 2 * S) (by push_cast; grind)
    · exact mid 0 (.inl (by linarith))
    · exact mid (a + b - 2 * S + 1) (by push_cast; grind)
  · rcases hm with h | h | h
    · exact mid (a - b - 1) (by push_cast; grind)
    · exact mid 0 (.inl (by linarith))
    · exact mid (a - b) (by push_cast; grind)

/-! ### Open rectangles as connected components -/

private def box (f g : Plane →L[ℝ] ℝ) (l r b t : ℝ) : Set Plane :=
  {q | l < f q ∧ f q < r ∧ b < g q ∧ g q < t}

private def closedBox (f g : Plane →L[ℝ] ℝ) (l r b t : ℝ) : Set Plane :=
  {q | l ≤ f q ∧ f q ≤ r ∧ b ≤ g q ∧ g q ≤ t}

variable {f g : Plane →L[ℝ] ℝ} {l r b t : ℝ} {U : Set Plane} {p : Plane}

private theorem box_subset : box f g l r b t ⊆ closedBox f g l r b t :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

private theorem isClosed_closedBox : IsClosed (closedBox f g l r b t) :=
  (isClosed_le continuous_const f.continuous).inter
    ((isClosed_le f.continuous continuous_const).inter
      ((isClosed_le continuous_const g.continuous).inter
        (isClosed_le g.continuous continuous_const)))

private theorem closedBox_subset (hp : p ∈ box f g l r b t) :
    closedBox f g l r b t ⊆ closure (box f g l r b t) := by
  intro q hq
  refine closure_mono ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ q p))
  rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
  obtain rfl : c = 1 - d := by linarith
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hq
  simp only [box, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem component_iff (hp : p ∈ U) :
    connectedComponentIn U p = box f g l r b t ↔ p ∈ box f g l r b t ∧
      ∀ q, (q ∈ box f g l r b t → q ∈ U) ∧
        (q ∈ U → q ∈ closedBox f g l r b t → q ∈ box f g l r b t) := by
  have hc : IsPreconnected (box f g l r b t) :=
    ((convex_halfSpace_gt f.isLinear l).inter ((convex_halfSpace_lt f.isLinear r).inter
      ((convex_halfSpace_gt g.isLinear b).inter (convex_halfSpace_lt g.isLinear t)))).isPreconnected
  have ho : IsOpen (box f g l r b t) :=
    (isOpen_lt continuous_const f.continuous).inter ((isOpen_lt f.continuous continuous_const).inter
      ((isOpen_lt continuous_const g.continuous).inter (isOpen_lt g.continuous continuous_const)))
  constructor
  · intro he
    have h : p ∈ box f g l r b t := he ▸ mem_connectedComponentIn hp
    have k : box f g l r b t ⊆ U := he ▸ connectedComponentIn_subset U p
    refine ⟨h, fun q => ⟨@k q, fun hq hb => ?_⟩⟩
    have hs := (hc.subset_closure (Set.subset_inter subset_closure k)
      Set.inter_subset_left).subset_connectedComponentIn ⟨subset_closure h, hp⟩
        Set.inter_subset_right
    exact he ▸ hs ⟨closedBox_subset h hb, hq⟩
  · rintro ⟨h, k⟩
    refine Set.Subset.antisymm ?_ (hc.subset_connectedComponentIn h fun q => (k q).1)
    exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨p, mem_connectedComponentIn hp, h⟩ fun q hq =>
        (k q).2 (connectedComponentIn_subset U p hq.2)
          (closure_minimal box_subset isClosed_closedBox hq.1)

-- If every `w` in a nonempty open interval makes one of `s`, `w`, `s + w`, `s - w` an integer,
-- then `s` is an integer. The bounds make `s + γ` a natural number at most `2 * S`.
private theorem exists_nat {s lo hi : ℝ} {S γ : ℕ} (hlt : lo < hi) (h : ∀ w, lo < w → w < hi →
    (∃ n : ℤ, s = n ∨ w = n ∨ s + w = n ∨ s - w = n) ∧ -γ ≤ s ∧ s ≤ 2 * S - γ) :
    ∃ a ≤ 2 * S, s = a - γ := by
  have hc : (Set.range (fun n : ℤ => (n : ℝ)) ∪ Set.range (fun n : ℤ => n - s) ∪
      Set.range (fun n : ℤ => s - n)).Countable :=
    ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)
  obtain ⟨w, hw, hl, hh⟩ := (hc.dense_compl ℝ).exists_between hlt
  obtain ⟨⟨n, hn | rfl | hn | hn⟩, h₁, h₂⟩ := h w hl hh
  · subst hn
    have h₁ : -(γ : ℤ) ≤ n := by exact_mod_cast h₁
    have h₂ : n ≤ 2 * S - γ := by exact_mod_cast h₂
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + γ by omega)
    exact ⟨a, by omega, by rw [eq_sub_iff_add_eq]; exact_mod_cast ha⟩
  · exact (hw (.inl (.inl ⟨n, rfl⟩))).elim
  · exact (hw (.inl (.inr ⟨n, by simp [← hn]⟩))).elim
  · exact (hw (.inr ⟨n, by simp [← hn]⟩)).elim

/-! ### Searching for a rectangle on the sample points -/

private def strict (k l r a : ℕ) : Bool := decide (4 * (k + l) < a) && decide (a < 4 * (k + r))

private def weak (k l r a : ℕ) : Bool := decide (4 * (k + l) ≤ a) && decide (a ≤ 4 * (k + r))

-- `o` tests whether a sample point is in the white interior. Some open rectangle with sides on
-- integer level lines of `u` and `v` contains `p`, all its sample points are in the interior, and
-- no sample point on its boundary is.
private def search (S k m : ℕ) (o : Pos → Bool) (u v : Pos → ℕ) (p : Pos) : Bool :=
  (List.range (2 * S + 1)).any fun l => (List.range (2 * S + 1)).any fun r =>
    (List.range (2 * S + 1)).any fun b => (List.range (2 * S + 1)).any fun t =>
      strict k l r (u p) && strict m b t (v p) && (grid S).all fun q =>
        (!(strict k l r (u q) && strict m b t (v q)) || o q) &&
          (!o q || !(weak k l r (u q) && weak m b t (v q)) ||
            strict k l r (u q) && strict m b t (v q))

-- On the sample points, `u` and `v` are the functionals `f` and `g` in quarters, shifted by `k`
-- and `m + β`. `f` and `g` are `x` and `y`, or `x + y` and `x - y`.
private structure Axes (S : ℕ) (f g : Plane →L[ℝ] ℝ) (u v : Pos → ℕ) (k m β : ℕ) : Prop where
  left : ∀ q ∈ grid S, f (pt S q) = u q / 4 - k
  right : ∀ q ∈ grid S, g (pt S q) = v q / 4 - (m + β)
  near : ∀ {z q}, Adj z q → Near (f z) (f q) ∧ Near (g z) (g q)
  inside : square 0 S ⊆ closedBox f g 0 (2 * S) (-β) (2 * S - β)
  bounds : closedBox f g 0 (2 * S) (-β) (2 * S - β) ⊆ square (-S) (2 * S)
  point : ∀ s w, ∃ z, f z = s ∧ g z = w
  int : ∀ (z : Plane) (n : ℤ), z.1 = n ∨ z.2 = n ∨ z.1 + z.2 = n ∨ z.1 - z.2 = n →
    ∃ n : ℤ, f z = n ∨ g z = n ∨ f z + g z = n ∨ f z - g z = n

private noncomputable abbrev X : Plane →L[ℝ] ℝ := .fst ℝ ℝ ℝ
private noncomputable abbrev Y : Plane →L[ℝ] ℝ := .snd ℝ ℝ ℝ

private theorem axes_straight (S : ℕ) : Axes S X Y Prod.fst Prod.snd S S 0 where
  left q _ := rfl
  right q _ := by simp [pt]
  near h := ⟨h.1, h.2.1⟩
  inside z := by simp [closedBox, square]; grind
  bounds z := by simp [closedBox, square]; grind
  point s w := ⟨(s, w), rfl, rfl⟩
  int _ n h := ⟨n, h⟩

private theorem axes_tilted (S : ℕ) : Axes S (X + Y) (X - Y) (fun q => q.1 + q.2)
    (fun q => q.1 + (16 * S + 4) - q.2) (2 * S) (3 * S + 1) S where
  left q _ := by simp [pt]; ring
  right q h := by
    have := (mem_grid.mp h).2
    simp [pt, Nat.cast_sub (show q.2 ≤ q.1 + (16 * S + 4) by omega)]; ring
  near h := h.2.2
  inside z := by simp [closedBox, square]; grind
  bounds z := by simp [closedBox, square]; grind
  point s w := ⟨((s + w) / 2, (s - w) / 2), by simp; ring, by simp; ring⟩
  int z n h := by
    rcases h with h | h | h | h
    · exact ⟨2 * n, .inr (.inr (.inl (by simp [← h]; ring)))⟩
    · exact ⟨2 * n, .inr (.inr (.inr (by simp [← h]; ring)))⟩
    · exact ⟨n, .inl h⟩
    · exact ⟨n, .inr (.inl h)⟩

section

variable {S k m β : ℕ} {u v : Pos → ℕ} {o : Pos → Bool}

private theorem Axes.search_iff (A : Axes S f g u v k m β)
    (ho : ∀ q ∈ grid S, o q = true ↔ pt S q ∈ U) {p : Pos} (hp : p ∈ grid S) :
    search S k m o u v p = true ↔ ∃ l ≤ 2 * S, ∃ r ≤ 2 * S, ∃ b ≤ 2 * S, ∃ t ≤ 2 * S,
      pt S p ∈ box f g l r (b - β) (t - β) ∧ ∀ q ∈ grid S,
        (pt S q ∈ box f g l r (b - β) (t - β) → pt S q ∈ U) ∧
        (pt S q ∈ U → pt S q ∈ closedBox f g l r (b - β) (t - β) →
          pt S q ∈ box f g l r (b - β) (t - β)) := by
  have hs {q : Pos} (hq : q ∈ grid S) (l r b t : ℕ) :
      (strict k l r (u q) && strict m b t (v q)) = true ↔
        pt S q ∈ box f g l r (b - β) (t - β) := by
    simp only [strict, box, Set.mem_ofPred_eq, A.left q hq, A.right q hq, Bool.and_eq_true,
      decide_eq_true_eq, ← Nat.cast_lt (α := ℝ)]
    push_cast
    grind
  have hw {q : Pos} (hq : q ∈ grid S) (l r b t : ℕ) :
      (weak k l r (u q) && weak m b t (v q)) = true ↔
        pt S q ∈ closedBox f g l r (b - β) (t - β) := by
    simp only [weak, closedBox, Set.mem_ofPred_eq, A.left q hq, A.right q hq, Bool.and_eq_true,
      decide_eq_true_eq, ← Nat.cast_le (α := ℝ)]
    push_cast
    grind
  have e (x y z : Bool) : ((!x || z) && (!z || !y || x)) = true ↔
      (x = true → z = true) ∧ (z = true → y = true → x = true) := by revert x y z; decide
  simp +contextual only [search, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    List.all_eq_true, e, Bool.and_eq_true (_ && _) (List.all _ _), hs, hw, ho, hp]

private theorem Axes.sound (A : Axes S f g u v k m β)
    (ho : ∀ q ∈ grid S, o q = true ↔ pt S q ∈ U) (hU : ∀ z q, Adj z q → q ∈ U → z ∈ U)
    {p : Plane} {p' : Pos} (hp : p ∈ U) (hp' : p' ∈ grid S) (h : Adj p (pt S p'))
    (hb : search S k m o u v p' = true) :
    ∃ l r b t : ℝ, connectedComponentIn U p = box f g l r b t := by
  obtain ⟨l, hl, r, hr, b, hb, t, ht, hb', hall⟩ := (A.search_iff ho hp').mp hb
  have mono {z q : Plane} (h : Adj z q) :
      (q ∈ box f g l r (b - β) (t - β) → z ∈ box f g l r (b - β) (t - β)) ∧
        (z ∈ closedBox f g l r (b - β) (t - β) → q ∈ closedBox f g l r (b - β) (t - β)) := by
    obtain ⟨hf, hg⟩ := A.near h
    have h₁ (n : ℕ) := hf n
    have h₂ (n : ℕ) := hg (n - β)
    have k₁ (n : ℕ) := hf.lt n
    have k₂ (n : ℕ) := hg.lt (n - β)
    push_cast at *
    exact ⟨fun h => ⟨(k₁ l).1 h.1, (k₁ r).2 h.2.1, (k₂ b).1 h.2.2.1, (k₂ t).2 h.2.2.2⟩,
      fun h => ⟨(h₁ l).1 h.1, (h₁ r).2 h.2.1, (h₂ b).1 h.2.2.1, (h₂ t).2 h.2.2.2⟩⟩
  have near {q} (hq : q ∈ closedBox f g l r (b - β) (t - β)) :
      ∃ q' ∈ grid S, Adj q (pt S q') ∧ Adj (pt S q') q := by
    have hr' : (r : ℝ) ≤ 2 * S := by exact_mod_cast hr
    have ht' : (t : ℝ) ≤ 2 * S := by exact_mod_cast ht
    exact sample (A.bounds ⟨l.cast_nonneg.trans hq.1, hq.2.1.trans hr',
      by linarith [hq.2.2.1, b.cast_nonneg (α := ℝ)], by linarith [hq.2.2.2]⟩)
  refine ⟨l, r, b - β, t - β, (component_iff hp).mpr ⟨(mono h).1 hb', fun q => ⟨fun hq => ?_,
    fun hq hq'' => ?_⟩⟩⟩
  · obtain ⟨q', hq', e, e'⟩ := near (box_subset hq)
    exact hU _ _ e ((hall q' hq').1 ((mono e').1 hq))
  · obtain ⟨q', hq', e, e'⟩ := near hq''
    exact (mono e).1 ((hall q' hq').2 (hU _ _ e' hq) ((mono e).2 hq''))

private theorem Axes.complete (A : Axes S f g u v k m β)
    (ho : ∀ q ∈ grid S, o q = true ↔ pt S q ∈ U) (hU : ∀ z q, Adj z q → q ∈ U → z ∈ U)
    (hK : U ⊆ square 0 S) {p : Pos} (hp : pt S p ∈ U) (hp' : p ∈ grid S)
    (h : connectedComponentIn U (pt S p) = box f g l r b t) : search S k m o u v p = true := by
  obtain ⟨hb, hall⟩ := (component_iff hp).mp h
  have range {z} (hz : z ∈ closedBox f g l r b t) : z ∈ closedBox f g 0 (2 * S) (-β) (2 * S - β) :=
    closure_minimal (fun q hq => A.inside (hK ((hall q).1 hq))) isClosed_closedBox
      (closedBox_subset hb hz)
  -- On the boundary of the rectangle one of the four functionals is an integer.
  have edge {z} (hz : z ∈ closedBox f g l r b t) (hz' : z ∉ box f g l r b t) :
      ∃ n : ℤ, f z = n ∨ g z = n ∨ f z + g z = n ∨ f z - g z = n := by
    by_contra hn
    have hn' (n : ℤ) : ¬(z.1 = n ∨ z.2 = n ∨ z.1 + z.2 = n ∨ z.1 - z.2 = n) :=
      fun h => hn (A.int z n h)
    push Not at hn'
    obtain ⟨q, hq, hq'⟩ := ((mem_closure_iff_frequently.mp (closedBox_subset hb hz)).and_eventually
      (adj_nhds z)).exists
    exact hz' ((hall z).2 (hU _ _ ⟨hq'.1.symm fun n => (hn' n).1, hq'.2.1.symm fun n => (hn' n).2.1,
      hq'.2.2.1.symm fun n => (hn' n).2.2.1, hq'.2.2.2.symm fun n => (hn' n).2.2.2⟩
        ((hall q).1 hq)) hz)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := id hb
  have F {s : ℝ} (hs : s = l ∨ s = r) : ∃ a ≤ 2 * S, s = a := by
    simpa using exists_nat (S := S) (γ := 0) (h₃.trans h₄) fun w hw hw' => by
      obtain ⟨z, rfl, rfl⟩ := A.point s w
      have hz : z ∈ closedBox f g l r b t := by
        rcases hs with h | h <;> exact ⟨by linarith, by linarith, hw.le, hw'.le⟩
      exact ⟨edge hz fun e => by rcases hs with h | h <;> linarith [e.1, e.2.1],
        by simpa using (range hz).1, by simpa using (range hz).2.1⟩
  have G {s : ℝ} (hs : s = b ∨ s = t) : ∃ a ≤ 2 * S, s = a - β := by
    refine exists_nat (h₁.trans h₂) fun w hw hw' => ?_
    obtain ⟨z, rfl, rfl⟩ := A.point w s
    have hz : z ∈ closedBox f g l r b t := by
      rcases hs with h | h <;> exact ⟨hw.le, hw'.le, by linarith, by linarith⟩
    refine ⟨?_, (range hz).2.2.1, (range hz).2.2.2⟩
    obtain ⟨n, h | h | h | h⟩ := edge hz fun e => by
      rcases hs with h | h <;> linarith [e.2.2.1, e.2.2.2]
    · exact ⟨n, .inr (.inl h)⟩
    · exact ⟨n, .inl h⟩
    · exact ⟨n, .inr (.inr (.inl (by rw [add_comm, h])))⟩
    · exact ⟨-n, .inr (.inr (.inr (by rw [← neg_sub, h]; simp)))⟩
  obtain ⟨l', hl, rfl⟩ := F (.inl rfl)
  obtain ⟨r', hr, rfl⟩ := F (.inr rfl)
  obtain ⟨b', hb', rfl⟩ := G (.inl rfl)
  obtain ⟨t', ht, rfl⟩ := G (.inr rfl)
  exact (A.search_iff ho hp').mpr ⟨l', hl, r', hr, b', hb', t', ht, hb, fun q _ => hall _⟩

end

/-! ### The check -/

private def size (i : Board) : ℕ := i.length + (i.getD 0 []).length + 1

-- `Near` and `Adj` on the sample points.
private def near (a b : ℕ) : Bool := decide (a / 4 * 4 ≤ b) && decide (b ≤ (a + 3) / 4 * 4)

private def adj (S : ℕ) (z q : Pos) : Bool :=
  near z.1 q.1 && near z.2 q.2 && near (z.1 + z.2) (q.1 + q.2) &&
    near (z.1 + (16 * S + 4) - z.2) (q.1 + (16 * S + 4) - q.2)

-- `whitePart` for the table entry `k` on the sample points.
private def part (S r c k : ℕ) (z : Pos) : Bool :=
  decide (4 * (r + S) ≤ z.1) && decide (z.1 ≤ 4 * (r + S) + 4) &&
    decide (4 * (c + S) ≤ z.2) && decide (z.2 ≤ 4 * (c + S) + 4) &&
    (decide (k = 0) || decide (k = 1) && decide (4 * (r + c + 2 * S + 1) ≤ z.1 + z.2) ||
      decide (k = 2) && decide (z.2 + 4 * r ≤ z.1 + 4 * c) ||
      decide (k = 3) && decide (z.1 + 4 * c ≤ z.2 + 4 * r) ||
      decide (4 ≤ k) && decide (z.1 + z.2 ≤ 4 * (r + c + 2 * S + 1)))

private def white (a : Board × Board) (z : Pos) : Bool :=
  (List.range a.1.length).any fun r => (List.range (a.1.getD 0 []).length).any fun c =>
    decide (cell a.1 r c = 0) && part (size a.1) r c (cell a.2 r c) z

-- The sample point `q` is in the white interior.
private def opened (a : Board × Board) (q : Pos) : Bool :=
  (grid (size a.1)).all fun z => !adj (size a.1) z q || white a z

private def rectangles (a : Board × Board) : Bool :=
  (grid (size a.1)).all fun p => !opened a p ||
    (search (size a.1) (size a.1) (size a.1) (opened a) Prod.fst Prod.snd p ||
      search (size a.1) (2 * size a.1) (3 * size a.1 + 1) (opened a) (fun q => q.1 + q.2)
        (fun q => q.1 + (16 * size a.1 + 4) - q.2) p)

private def clues (a : Board × Board) : Bool :=
  (List.range a.1.length).all fun r => (List.range (a.1.getD 0 []).length).all fun c =>
    !decide (2 ≤ cell a.1 r c) || decide (((List.range a.1.length ×ˢ
      List.range (a.1.getD 0 []).length).filter fun q =>
        (decide (q.1 + 1 = r) && decide (q.2 = c) || (decide (q.1 = r + 1) && decide (q.2 = c) ||
          (decide (q.1 = r) && decide (q.2 + 1 = c) ||
            decide (q.1 = r) && decide (q.2 = c + 1)))) &&
          (decide (cell a.1 q.1 q.2 = 0) && !decide (cell a.2 q.1 q.2 = 0))).length =
      cell a.1 r c - 2)

private def check (a : Board × Board) : Bool :=
  (a.1.all fun row => decide (row.length = (a.1.getD 0 []).length)) &&
    (a.1.all fun row => row.all fun x => decide (x ≤ 6)) && (clues a && rectangles a)

/-! ### The check runs in polynomial time -/

attribute [local fun_prop] PolyRaw.le

private theorem size_le (i : Board) : i.length + (i.getD 0 []).length ≤ (bitEncode i).length := by
  cases i with
  | nil => simp
  | cons row rows =>
    have h₁ := PolyRaw.length_le_encode_list row
    have h₂ := PolyRaw.length_le_encode_list rows
    simp only [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons,
      List.getD_cons_zero]
    omega

variable {α : Type} [BitstringEncoding α]

@[local fun_prop]
private theorem raw_size {i : α → Board} (hi : PolyRaw i) : PolyRaw fun a => size (i a) := by
  unfold size
  fun_prop

@[local fun_prop]
private theorem raw_range {i : α → Board} (hi : PolyRaw i) (m n : ℕ) :
    PolyRaw fun a => List.range (m * size (i a) + n) :=
  hi.comp (.range (g := fun i => m * size i + n) (by fun_prop) (.C m * (.X + 1) + .C n) fun i => by
    simpa [size] using Nat.mul_le_mul_left m (Nat.succ_le_succ (size_le i)))

@[local fun_prop]
private theorem raw_product {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => l a ×ˢ m a :=
  .listFlatMap (f := fun a x => (m a).map (Prod.mk x)) hl (by fun_prop)

private theorem raw_check : PolyRaw check := by
  unfold check clues rectangles search strict weak opened adj near white part grid cell
  fun_prop

/-! ### Correctness of the check -/

private def optionOf (k : ℕ) : Fin 5 := ⟨min k 4, by omega⟩

private def options (w : Board) (r c : ℕ) : Fin 5 := optionOf (cell w r c)

private theorem near_iff (a b n : ℕ) :
    near a b = true ↔ Near ((a : ℝ) / 4 - n) ((b : ℝ) / 4 - n) := by
  have e (a : ℕ) (m : ℤ) : ((m : ℝ) ≤ a / 4 - n ↔ 4 * (m + n) ≤ a) ∧
      ((a : ℝ) / 4 - n ≤ m ↔ a ≤ 4 * (m + n)) := by
    simp only [← Int.cast_le (R := ℝ)]
    push_cast
    constructor <;> constructor <;> intro <;> linarith
  simp only [near, Near, Bool.and_eq_true, decide_eq_true_eq, e]
  refine ⟨fun h m => ⟨fun _ => by omega, fun _ => by omega⟩, fun h => ?_⟩
  have h₁ := (h (a / 4 - n : ℤ)).1
  have h₂ := (h ((a + 3) / 4 - n : ℤ)).2
  omega

private theorem adj_iff {S : ℕ} {z q : Pos} (hz : z ∈ grid S) (hq : q ∈ grid S) :
    adj S z q = true ↔ Adj (pt S z) (pt S q) := by
  have hz' := (mem_grid.mp hz).2
  have hq' := (mem_grid.mp hq).2
  rw [adj, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, near_iff _ _ S, near_iff _ _ S,
    near_iff _ _ (2 * S), near_iff _ _ (4 * S + 1), and_assoc, and_assoc, Adj,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  push_cast [pt]
  ring_nf

private theorem white_iff (a : Board × Board) (z : Pos) :
    white a z = true ↔ pt (size a.1) z ∈ whiteSet a.1 (options a.2) := by
  have e (S r c k : ℕ) (z : Pos) :
      part S r c k z = true ↔ pt S z ∈ whitePart r c (optionOf k) := by
    simp only [part, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, whitePart,
      Set.mem_ofPred_eq, pt, optionOf, ← Nat.cast_le (α := ℝ)]
    push_cast
    rcases k with _ | _ | _ | _ | k <;> simp <;> grind
  simp [white, whiteSet, options, e]

private theorem whiteSet_adj (i : Board) (s : ℕ → ℕ → Fin 5) (z q : Plane) (h : Adj z q)
    (hz : z ∈ whiteSet i s) : q ∈ whiteSet i s := by
  obtain ⟨r, hr, c, hc, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hz
  obtain ⟨hx, hy, hp, hm⟩ := h
  have k₁ := hx r
  have k₂ := hx (r + 1)
  have k₃ := hy c
  have k₄ := hy (c + 1)
  have k₅ := hp (r + c + 1)
  have k₆ := hm (r - c)
  push_cast at k₁ k₂ k₃ k₄ k₅ k₆
  refine ⟨r, hr, c, hc, h₀, k₁.1 h₁, k₂.2 h₂, k₃.1 h₃, k₄.2 h₄, ?_⟩
  split at h₅ <;> grind

private theorem whiteSet_subset (i : Board) (s : ℕ → ℕ → Fin 5) :
    whiteSet i s ⊆ square 0 (size i) := by
  rintro z ⟨r, hr, c, hc, -, h₁, h₂, h₃, h₄, -⟩
  have hr' : (r + 1 : ℝ) ≤ size i := by exact_mod_cast (show r + 1 ≤ size i by unfold size; omega)
  have hc' : (c + 1 : ℝ) ≤ size i := by exact_mod_cast (show c + 1 ≤ size i by unfold size; omega)
  exact ⟨r.cast_nonneg.trans h₁, h₂.trans hr', c.cast_nonneg.trans h₃, h₄.trans hc'⟩

private theorem opened_iff (a : Board × Board) (q : Pos) (hq : q ∈ grid (size a.1)) :
    opened a q = true ↔ pt (size a.1) q ∈ interior (whiteSet a.1 (options a.2)) := by
  have e : opened a q = true ↔ ∀ z ∈ grid (size a.1), Adj (pt (size a.1) z) (pt (size a.1) q) →
      pt (size a.1) z ∈ whiteSet a.1 (options a.2) := by
    simp only [opened, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      ← imp_iff_not_or, white_iff]
    exact forall₂_congr fun z hz => by rw [adj_iff hz hq]
  rw [e, mem_interior_iff (whiteSet_adj _ _)]
  refine ⟨fun h z hz => ?_, fun h z _ => h _⟩
  obtain ⟨z', hz', -, e⟩ := sample (hz.mem_square (Nat.succ_pos _)
    (whiteSet_subset _ _ (h q hq (.refl _))))
  exact whiteSet_adj _ _ _ _ e (h z' hz' (e.trans hz))

private def Rectangles (U : Set Plane) : Prop :=
  ∀ p ∈ U, ∃ l r b t : ℝ, connectedComponentIn U p = box X Y l r b t ∨
    connectedComponentIn U p = box (X + Y) (X - Y) l r b t

private theorem rectangles_iff (a : Board × Board) :
    rectangles a = true ↔ Rectangles (interior (whiteSet a.1 (options a.2))) := by
  have ho := opened_iff a
  have hU (z q : Plane) (h : Adj z q) (hq : q ∈ interior (whiteSet a.1 (options a.2))) :
      z ∈ interior (whiteSet a.1 (options a.2)) := by
    rw [mem_interior_iff (whiteSet_adj _ _)] at hq ⊢
    exact fun w hw => hq w (hw.trans h)
  have hK := interior_subset.trans (whiteSet_subset a.1 (options a.2))
  simp only [rectangles, List.all_eq_true, Bool.or_eq_true (!_), Bool.not_eq_true',
    ← Bool.not_eq_true, ← imp_iff_not_or]
  rw [forall₂_congr fun p hp => imp_congr_left (ho p hp)]
  refine ⟨fun h p hp => ?_, fun h p hp hp' => ?_⟩
  · obtain ⟨p', hp', e₁, e₂⟩ := sample ((Adj.refl p).mem_square (Nat.succ_pos _) (hK hp))
    rcases Bool.or_eq_true _ _ ▸ h p' hp' (hU _ _ e₂ hp) with h | h
    · obtain ⟨l, r, b, t, h⟩ := (axes_straight _).sound ho hU hp hp' e₁ h
      exact ⟨l, r, b, t, .inl h⟩
    · obtain ⟨l, r, b, t, h⟩ := (axes_tilted _).sound ho hU hp hp' e₁ h
      exact ⟨l, r, b, t, .inr h⟩
  · obtain ⟨l, r, b, t, h | h⟩ := h _ hp'
    · exact Bool.or_eq_true _ _ ▸ .inl ((axes_straight _).complete ho hU hK hp' hp h)
    · exact Bool.or_eq_true _ _ ▸ .inr ((axes_tilted _).complete ho hU hK hp' hp h)

private def Clues (i : Board) (s : ℕ → ℕ → Fin 5) : Prop :=
  ∀ r < i.length, ∀ c < (i.getD 0 []).length, 2 ≤ cell i r c →
    ((Finset.range i.length ×ˢ Finset.range (i.getD 0 []).length).filter fun q =>
        (q.1 + 1 = r ∧ q.2 = c ∨ q.1 = r + 1 ∧ q.2 = c ∨
          q.1 = r ∧ q.2 + 1 = c ∨ q.1 = r ∧ q.2 = c + 1) ∧
        cell i q.1 q.2 = 0 ∧ s q.1 q.2 ≠ 0).card = cell i r c - 2

private theorem check_iff (a : Board × Board) : check a = true ↔ WellFormed a.1 ∧
    Clues a.1 (options a.2) ∧ Rectangles (interior (whiteSet a.1 (options a.2))) := by
  have hn (r c : ℕ) : options a.2 r c = 0 ↔ cell a.2 r c = 0 := by
    rw [options, Fin.ext_iff]
    change min _ 4 = 0 ↔ _
    omega
  have hc : clues a = true ↔ Clues a.1 (options a.2) := by
    simp only [clues, Clues, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ← imp_iff_not_or, decide_eq_true_eq, ne_eq, hn]
    simp only [Finset.card_def, Finset.filter_val, Finset.product_val, Finset.range_val,
      Multiset.range, Multiset.coe_product, Multiset.filter_coe, Multiset.coe_card,
      Bool.decide_and, Bool.decide_or, decide_not]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hc, rectangles_iff,
    WellFormed]

-- The table of a solution is accepted, and its encoding is quadratically bounded.
private theorem exists_check {i : Board} (hw : WellFormed i) (h : ShakashakaFeasible i) :
    ∃ w : Board, check (i, w) = true ∧
      (bitEncode w).length ≤ (bitEncode i).length * (14 * (bitEncode i).length + 1) := by
  obtain ⟨s, hc, hg⟩ := h
  let w : Board := (List.range i.length).map fun r =>
    (List.range (i.getD 0 []).length).map fun c => (s r c).val
  have hs (r) (hr : r < i.length) (c) (hc : c < (i.getD 0 []).length) : options w r c = s r c := by
    apply Fin.ext
    simp only [List.getD_eq_getElem?_getD] at hc
    simp [options, optionOf, w, cell, List.getD_eq_getElem?_getD, hr, hc,
      Nat.le_of_lt_succ (s r c).isLt]
  refine ⟨w, (check_iff _).mpr ⟨hw, fun r hr c hc' h₂ => ?_, ?_⟩, ?_⟩
  · rw [← hc r hr c hc' h₂]
    refine congrArg _ (Finset.filter_congr fun q hq => ?_)
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hq
    rw [hs _ (Finset.mem_range.mp h₁) _ (Finset.mem_range.mp h₂)]
  · rwa [show whiteSet i (options w) = whiteSet i s from
      Set.ext fun p => exists_congr fun r => and_congr_right fun hr => exists_congr fun c =>
        and_congr_right fun hc => by rw [hs r hr c hc]]
  · have hi := size_le i
    refine (PolyRaw.length_encode_list_le w ((i.getD 0 []).length * (2 * 3 + 1)) ?_).trans ?_
    · intro row hrow
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
      refine (PolyRaw.length_encode_list_le _ 3 fun x hx => ?_).trans (by simp)
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      exact (BinaryNatEncoding.length_bitEncode _).trans_le (Nat.size_le.mpr (by omega))
    · simp only [w, List.length_map, List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- **SHAKASHAKA belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem shakashaka_mem_NP : shakashakaDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw hc hd hc hd (P := fun i => WellFormed i ∧ ShakashakaFeasible i)
    (fun x => ?_) raw_check (fun i w h => ?_) (.X * (.C 14 * .X + 1)) fun i h => ?_
  · cases hx : bitDecode (α := Board) x <;> simp [shakashakaDec, hx]
  · obtain ⟨hw, h⟩ := (check_iff _).mp h
    exact ⟨hw, options w, h⟩
  · simpa using exists_check h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.Shakashaka
