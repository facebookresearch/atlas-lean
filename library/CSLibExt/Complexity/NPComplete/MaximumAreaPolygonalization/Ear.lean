/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Pocket
public import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Fan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic

/-!
# Oriented triangle decompositions

A binary split of a boundary path records the triangle touching its closing
edge and the two remaining paths. Each split must have the same orientation.
An antisymmetric function on the directed edges cancels on the internal
diagonals. We use this both for the area and for signed ray crossings.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary

local notation "V" => ℝ × ℝ
local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

variable {a b c d x y z : V} {l r : List (V)} {s : ℝ}

/-- Signed twice area in the indicated order, using `Jung.ori'`. -/
abbrev turn := MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung.ori'

/-- The signed twice area is the sum of the shoelace terms on the three directed edges. -/
theorem turn_eq (a b c : V) : turn a b c = term (a, b) + term (b, c) + term (c, a) := by
  unfold turn MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung.ori' term
  ring

/-- Cyclic relabeling preserves the signed twice area by `SimpleGraph.PlanarGrid.turn_rot`. -/
theorem turn_cycle (a b c : V) : turn a b c = turn b c a :=
  SimpleGraph.PlanarGrid.turn_rot a b c

/-- Exchanging the last two vertices negates the signed twice area by
`SimpleGraph.PlanarGrid.turn_swap`. -/
theorem turn_swap (a b c : V) : turn a b c = -turn a c b :=
  SimpleGraph.PlanarGrid.turn_swap a b c

/-- Strictly oriented recursive triangulation of the path from `a` through
the list to `b`, closed by the edge from `b` to `a`. Every triangle has
positive signed twice area after multiplication by `s`. An empty list
records a single edge and requires no triangle. -/
inductive Fill (s : ℝ) : (V) → List (V) → (V) → Prop
  | nil (a b : V) : Fill s a [] b
  | split {a b c : V} {l r : List (V)}
      (left : Fill s a l b) (right : Fill s b r c) (sign : 0 < s * turn a b c) :
      Fill s a (l ++ b :: r) c

private theorem pivot {m : List (V)} (h : Fill s a m c) (he : m = b :: l)
    (h' : Fill s c r a) : Fill s b (l ++ c :: r) a := by
  induction h generalizing b l r with
  | nil => contradiction
  | @split a x c u v left right sign ih _ =>
    have h'' := Fill.split right h' (by rwa [← turn_cycle])
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h''
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [List.append_assoc, List.cons_append]
      exact ih rfl h''

/-- A list admitting a recursive triangulation, based at its last-to-first edge. -/
def Filled (s : ℝ) (l : List (V)) : Prop :=
  ∃ a m b, l = a :: (m ++ [b]) ∧ Fill s a m b

/-- Read a triangulation at the last-to-first edge of the displayed list. -/
theorem filled_iff : Filled s (a :: (l ++ [b])) ↔ Fill s a l b := by
  refine ⟨?_, fun h => ⟨_, _, _, rfl, h⟩⟩
  rintro ⟨x, m, y, he, h⟩
  simp only [List.cons.injEq] at he
  have hm : l.length = m.length := by
    have := congrArg List.length he.2
    simpa using this
  have hl := List.append_inj_left he.2 hm
  subst m
  simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact h

private theorem shift (h : Filled s (a :: l)) : Filled s (l ++ [a]) := by
  obtain ⟨u, m, w, he, h'⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  cases m with
  | nil => exact ⟨w, [], _, rfl, .nil _ _⟩
  | cons b m =>
    rw [List.cons_append, List.cons_append, filled_iff]
    exact pivot h' rfl (.nil _ _)

/-- Moving an initial block to the end preserves a triangulation. -/
theorem Filled.rotate (h : Filled s (l ++ r)) : Filled s (r ++ l) := by
  induction l generalizing r with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.cons_append] at h
    have hc := shift h
    rw [List.append_assoc] at hc
    simpa using ih hc

/-- Glue triangulations along the common closing edge, taken in opposite
directions. The result traverses the two outer paths in order. -/
theorem glue (h : Fill s a l b) (h' : Fill s b r a) : Filled s (a :: (l ++ b :: r)) := by
  cases l with
  | nil =>
    have hh := Filled.rotate (l := b :: r) (r := [a]) (s := s)
    simpa using hh (by simpa using (filled_iff.mpr h'))
  | cons x l =>
    have hh := filled_iff.mpr (pivot h (b := x) (l := l) rfl h')
    exact Filled.rotate (l := x :: (l ++ b :: r)) (r := [a]) hh

private def integral (f : (D) → ℝ) (es : List (D)) := (es.map f).sum

private theorem balance {f : (D) → ℝ} (h : Fill s a l b) (hf : ∀ x y, f (x, y) = -f (y, x))
    (ht : ∀ x y z, 0 < s * turn x y z → 0 ≤ f (x, y) + f (y, z) + f (z, x)) :
    0 ≤ integral f (path a l b) + f (b, a) := by
  induction h with
  | nil a b =>
    simp only [path, integral, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    linarith [hf a b]
  | @split a b c l r _ _ sign ih ih' =>
    rw [path_split, show ∀ u v, integral f (u ++ v) = integral f u + integral f v by
      intros; simp [integral]]
    linarith only [ih, ih', ht _ _ _ sign, hf b a, hf c b]

/-- Nonnegativity of the sum of an antisymmetric edge function follows
from its nonnegativity around each triangle of the chosen orientation. -/
theorem Filled.nonneg {f : (D) → ℝ} (h : Filled s l) (hf : ∀ x y, f (x, y) = -f (y, x))
    (ht : ∀ x y z, 0 < s * turn x y z → 0 ≤ f (x, y) + f (y, z) + f (z, x)) :
    0 ≤ ((edges l).map f).sum := by
  obtain ⟨a, m, b, rfl, h⟩ := h
  rw [edges_cons, path_split, path]
  simpa [integral] using balance h hf ht

private def flux (s : ℝ) (z d : V) (e : D) : ℝ :=
  if s * turn z d e.1 ≤ 0 ∧ 0 < s * turn z d e.2 ∧ 0 ≤ s * turn z e.1 e.2 then 1
  else 0

private def count (s : ℝ) (z d : V) (e : D) := flux s z d e - flux s z d e.swap

private theorem replace_exit (ha : 0 < s * turn z d a) (hb : s * turn z d b ≤ 0)
    (he : 0 ≤ s * turn z b a) (ht : 0 < s * turn a b c) :
    1 ≤ flux s z d (b, c) + flux s z d (c, a) := by
  have hs : 0 < s * turn z b c + s * turn z c a + s * turn z a b := by
    rw [show s * turn z b c + s * turn z c a + s * turn z a b = s * turn a b c by
      simp only [turn_eq, term]; ring]
    exact ht
  have h₀ : s * turn z d a * (s * turn z b c) + s * turn z d b * (s * turn z c a) +
      s * turn z d c * (s * turn z a b) = 0 := by simp only [turn_eq, term]; ring
  rw [turn_swap z b a, mul_neg] at he
  have he' : s * turn z a b ≤ 0 := by linarith
  by_cases h : s * turn z d c ≤ 0
  · have hc : 0 ≤ s * turn z c a := by
      by_contra! hh
      have hbc : 0 < s * turn z b c := by linarith
      linarith only [h₀, mul_pos ha hbc, mul_nonneg_of_nonpos_of_nonpos hb hh.le,
        mul_nonneg_of_nonpos_of_nonpos h he']
    simp [flux, h, ha, hc, not_lt.mpr h]
  · have hc : 0 ≤ s * turn z b c := by
      by_contra! hh
      have hca : 0 < s * turn z c a := by linarith
      linarith only [h₀, mul_neg_of_pos_of_neg ha hh, mul_nonpos_of_nonpos_of_nonneg hb hca.le,
        mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge h) he']
    simp [flux, hb, h, lt_of_not_ge h, hc]

private theorem pay (ht : 0 < s * turn a b c) (h : count s z d (a, b) < 0) :
    0 ≤ count s z d (a, b) + count s z d (b, c) + count s z d (c, a) := by
  have h' : s * turn z d b ≤ 0 ∧ 0 < s * turn z d a ∧ 0 ≤ s * turn z b a := by
    by_contra hn
    simp only [count, flux, Prod.fst_swap, Prod.snd_swap, ite_eq_right hn] at h
    split at h <;> linarith
  have hh := replace_exit h'.2.1 h'.1 h'.2.2 ht
  simp only [count, Prod.swap_prod_mk, show flux s z d (b, a) = 1 from ite_eq_left h',
    show flux s z d (a, b) = 0 from ite_eq_right (fun h'' => (not_le.mpr h'.2.1) h''.1),
    show flux s z d (c, b) = 0 from ite_eq_right (fun h'' => (not_lt.mpr h'.1) h''.2.1),
    show flux s z d (a, c) = 0 from ite_eq_right (fun h'' => (not_le.mpr h'.2.1) h''.1)]
  linarith

private theorem crossings (h : Filled s l) (z d : V) :
    0 ≤ ((edges l).map (count s z d)).sum := by
  apply h.nonneg
  · intro x y
    simp [count]
  intro x y w ht
  by_cases h₁ : count s z d (x, y) < 0
  · exact pay ht h₁
  by_cases h₂ : count s z d (y, w) < 0
  · rw [turn_cycle] at ht
    linarith only [pay ht h₂]
  by_cases h₃ : count s z d (w, x) < 0
  · rw [← turn_cycle w x y] at ht
    linarith only [pay ht h₃]
  linarith only [h₁, h₂, h₃]

private theorem hit (hx : s * turn z d x ≤ 0) (hy : 0 < s * turn z d y)
    (hz : 0 ≤ s * turn z x y) :
    ∃ t : ℝ, 0 ≤ t ∧ z + t • (d - z) ∈ segment ℝ x y := by
  let k := s * turn z d y - s * turn z d x
  have hk : 0 < k := sub_pos.mpr (hx.trans_lt hy)
  refine ⟨s * turn z x y / k, div_nonneg hz hk.le, s * turn z d y / k,
    -(s * turn z d x) / k, div_nonneg hy.le hk.le, div_nonneg (neg_nonneg.mpr hx) hk.le,
    ?_, ?_⟩
  · rw [← add_div, ← sub_eq_add_neg]
    exact div_self hk.ne'
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_sub, Prod.snd_sub] <;> field_simp <;>
      simp only [k, turn_eq, term] <;> ring

/-- The line from the midpoint of `a,c` at parameter zero through `b` at one. -/
def probe (a b c : V) (t : ℝ) : V :=
  ((1 - t) * (a.1 + c.1) / 2 + t * b.1, (1 - t) * (a.2 + c.2) / 2 + t * b.2)

private theorem probe_step (a b c : V) (k t : ℝ) :
    probe a b c k + t • (probe a b c (k + 1) - probe a b c k) = probe a b c (k + t) := by
  ext <;> simp [probe] <;> ring

private theorem flux_miss {k : ℝ} (h : ∀ t ≥ k, probe a b c t ∉ segment ℝ x y) :
    flux s (probe a b c k) (probe a b c (k + 1)) (x, y) = 0 := by
  apply ite_eq_right
  rintro ⟨hx, hy, hz⟩
  obtain ⟨t, ht, hm⟩ := hit hx hy hz
  rw [probe_step] at hm
  exact h (k + t) (by linarith) hm

private theorem no_cross {k : ℝ} {es : List (D)}
    (h : ∀ e ∈ es, ∀ t ≥ k, probe a b c t ∉ segment ℝ e.1 e.2) :
    (es.map (count s (probe a b c k) (probe a b c (k + 1)))).sum = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hm := h e List.mem_cons_self
    have hm' : ∀ t ≥ k, probe a b c t ∉ segment ℝ e.2 e.1 := by
      rw [segment_symm]
      exact hm
    rw [List.map_cons, List.sum_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    change (flux _ _ _ (e.1, e.2) - flux _ _ _ (e.2, e.1)) + 0 = 0
    rw [flux_miss hm, flux_miss hm', sub_self, add_zero]

private theorem heights (a b c : V) (k : ℝ) :
    turn (probe a b c k) (probe a b c (k + 1)) a = -turn a b c / 2 ∧
    turn (probe a b c k) (probe a b c (k + 1)) b = 0 ∧
    turn (probe a b c k) (probe a b c (k + 1)) c = turn a b c / 2 := by
  simp only [turn_eq, term, probe]
  constructor
  · ring
  constructor <;> ring

/-- At a vertex whose outward ray from the opposite midpoint misses the
rest of the boundary from parameter one onward, the turn has the weak
orientation of the triangulation. -/
theorem corner_sign (h : Filled s (a :: b :: c :: l))
    (hm : ∀ e ∈ path c l a, ∀ t ≥ (1 : ℝ), probe a b c t ∉ segment ℝ e.1 e.2) :
    0 ≤ s * turn a b c := by
  by_contra! hn
  have h' := crossings h (probe a b c 1) (probe a b c (1 + 1))
  rw [edges_cons, path, path, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
    no_cross hm] at h'
  obtain ⟨ha, hb, hc⟩ := heights a b c 1
  have hz : turn (probe a b c 1) b a = 0 := by simp only [turn_eq, term, probe]; ring
  apply (one_pos (α := ℝ)).not_ge
  simpa [count, flux, ha, hb, hc, hz, mul_div_assoc', hn, not_lt.mpr hn.le] using h'

/-- If the ray from the midpoint of the closing side through a proposed
ear vertex misses the remaining path, the ear has the weak orientation
of the triangulation of the remaining polygon. -/
theorem ear_sign (h : Filled s (a :: c :: l))
    (hm : ∀ e ∈ path c l a, ∀ t ≥ (0 : ℝ), probe a b c t ∉ segment ℝ e.1 e.2) :
    0 ≤ s * turn a b c := by
  by_contra! hn
  have h' := crossings h (probe a b c 0) (probe a b c (0 + 1))
  rw [edges_cons, path, List.map_cons, List.sum_cons, no_cross hm] at h'
  obtain ⟨ha, _, hc⟩ := heights a b c 0
  have hz : turn (probe a b c 0) c a = 0 := by simp only [turn_eq, term, probe]; ring
  rw [zero_add] at ha hc
  have hle : s * turn a b c / 2 ≤ 0 := by linarith
  apply (one_pos (α := ℝ)).not_ge
  simpa [count, flux, ha, hc, hz, mul_div_assoc', hn, not_lt.mpr hn.le, hle] using h'

private def height (k : ℝ) (p : V) := p.1 + k * p.2

private def wt (a b c p : V) := turn a b p / turn a b c

private def depth (a b c p : V) := wt a b c p + wt c b a p

/-- For real weights `u + v = 1`, signed twice area respects their affine combination in
its third vertex, by `SimpleGraph.PlanarGrid.turn_mix`. -/
theorem turn_mix {u v : ℝ} (hu : u + v = 1) (a b x y : V) :
    turn a b (u • x + v • y) = u * turn a b x + v * turn a b y := by
  have e : u • x + v • y = SimpleGraph.PlanarGrid.mix x y v := by
    rw [eq_sub_of_add_eq hu, SimpleGraph.PlanarGrid.mix, SimpleGraph.PlanarGrid.ray,
      sub_smul, one_smul, smul_sub]
    abel
  rw [e, eq_sub_of_add_eq hu]
  exact SimpleGraph.PlanarGrid.turn_mix a b x y v

open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment) in
/-- The signed twice area vanishes when the third point lies on the closed segment joining
the first two, by `SimpleGraph.PlanarGrid.turn_zero` and `segment_eq_segment`. -/
theorem turn_on_segment {z : V} (h : z ∈ segment ℝ a b) : turn a b z = 0 := by
  rw [← segment_eq_segment] at h
  exact SimpleGraph.PlanarGrid.turn_zero h

private theorem wt_mix {u v : ℝ} (hu : u + v = 1) (a b c x y : V) :
    wt a b c (u • x + v • y) = u * wt a b c x + v * wt a b c y := by
  unfold wt
  rw [turn_mix hu]
  ring

private theorem depth_mix {u v : ℝ} (hu : u + v = 1) (a b c x y : V) :
    depth a b c (u • x + v • y) = u * depth a b c x + v * depth a b c y := by
  unfold depth
  rw [wt_mix hu, wt_mix hu]
  ring

private theorem rev_turn (a b c : V) : turn c b a = -turn a b c := by
  rw [← turn_cycle a c b, turn_swap a c b]

private theorem reconstruct (ht : turn a b c ≠ 0) (x : V) :
    wt c b a x • a + (1 - depth a b c x) • b + wt a b c x • c = x := by
  unfold depth wt
  rw [rev_turn a b c]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> simp only [turn_eq, term] <;> ring

private theorem height_mix (k u v : ℝ) (p q : V) :
    height k (u • p + v • q) = u * height k p + v * height k q := by
  simp only [height, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem above {k : ℝ} {p : V} (hx : height k b < height k x)
    (hy : height k b < height k y) (hp : p ∈ segment ℝ x y) :
    height k b < height k p := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  rw [height_mix]
  rcases eq_or_lt_of_le hu with h | h
  · subst u
    simp only [zero_add] at huv
    simpa [huv] using hy
  linarith only [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hv,
    congrArg (fun t => t * height k b) huv]

private theorem ray_above {k t : ℝ} (ha : height k b < height k a)
    (hc : height k b < height k c) (ht : 1 ≤ t) :
    height k (probe a b c t) ≤ height k b := by
  have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (show 0 ≤ height k a + height k c - 2 * height k b by linarith)
  unfold height at hm ⊢
  unfold probe
  linarith only [hm]

private theorem axis {k : ℝ} {p : V} (ht : turn a b c ≠ 0) (ha : height k b < height k a)
    (hp : height k b < height k p) (h₀ : wt a b c p = 0) (hd : depth a b c p ≤ 1) :
    p ∈ segment ℝ a b ∧ p ≠ b := by
  have he := reconstruct ht p
  rw [h₀, zero_smul, add_zero] at he
  have hd' : depth a b c p = wt c b a p := by simp [depth, h₀]
  have hn : 0 ≤ wt c b a p := by
    have hh := congrArg (height k) he
    rw [height_mix, hd'] at hh
    by_contra! hu
    linarith [mul_neg_of_neg_of_pos hu (sub_pos.mpr ha)]
  exact ⟨⟨_, _, hn, sub_nonneg.mpr hd, by linarith, he⟩, fun h => (ne_of_lt hp) (by rw [h])⟩

private theorem barred {k : ℝ} {p : V} (ht : turn a b c ≠ 0) (ha : height k b < height k a)
    (hx : height k b < height k x) (hy : height k b < height k y)
    (hf : Fits (a, b) (x, y)) (hp : p ∈ segment ℝ x y)
    (h₁ : wt a b c x < 0) (h₂ : 0 < wt a b c p)
    (h₃ : depth a b c x ≤ 1) (h₄ : depth a b c p ≤ 1) : False := by
  let r := wt a b c p - wt a b c x
  have hr : 0 < r := sub_pos.mpr (h₁.trans h₂)
  let u := wt a b c p / r
  let v := -wt a b c x / r
  have hu : 0 < u := div_pos h₂ hr
  have hv : 0 < v := div_pos (neg_pos.mpr h₁) hr
  have huv : u + v = 1 := by
    unfold u v
    rw [← add_div, ← sub_eq_add_neg]
    exact div_self hr.ne'
  let q := u • x + v • p
  have hq : q ∈ segment ℝ x y :=
    convex_segment (𝕜 := ℝ) x y (left_mem_segment ..) hp hu.le hv.le huv
  have hw : wt a b c q = 0 := by
    unfold q
    rw [wt_mix huv]
    unfold u v
    ring
  have hd : depth a b c q ≤ 1 := by
    unfold q
    rw [depth_mix huv]
    linarith only [huv, mul_le_mul_of_nonneg_left h₃ hu.le, mul_le_mul_of_nonneg_left h₄ hv.le]
  have hn : q ≠ x := by intro he; rw [he] at hw; linarith
  have hm : q ≠ y := by
    intro he
    have h' : wt a b c p ≤ 0 := by
      obtain ⟨u', v', hu', hv', hs, he'⟩ := hp
      rw [← he', wt_mix hs, ← he, hw, mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hu' h₁.le
    linarith
  have hq' := (axis ht ha (above hx hy hq) hw hd).1
  rcases hf with he | he | he
  · exact hy.ne (congrArg (height k) (show b = y from congrArg Prod.snd he))
  · exact hx.ne (congrArg (height k) (show b = x from congrArg Prod.snd he))
  exact (he q hq' hq).2.elim hn hm

private def within (a b c p : V) := 0 < wt a b c p ∧ 0 < wt c b a p

private theorem flip_fit {e f : D} (h : Fits e f) : Fits e.swap f := by
  rcases h with rfl | rfl | h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  right; right
  intro z hz hw
  rw [Prod.fst_swap, Prod.snd_swap, segment_symm] at hz
  exact ⟨(h z hz hw).1.symm, (h z hz hw).2⟩

private theorem interior {k : ℝ} {p : V} (ht : turn a b c ≠ 0)
    (ha : height k b < height k a) (hc : height k b < height k c)
    (hx : height k b < height k x) (hy : height k b < height k y)
    (hf : Fits (a, b) (x, y)) (hg : Fits (b, c) (x, y)) (hp : p ∈ segment ℝ x y)
    (h₁ : turn a b x ≠ 0) (h₂ : turn c b x ≠ 0) (hw : within a b c p)
    (hd : depth a b c x ≤ depth a b c p) (h : depth a b c p ≤ 1) : within a b c x := by
  have ht' : turn c b a ≠ 0 := by rw [rev_turn]; exact neg_ne_zero.mpr ht
  constructor
  · rcases lt_or_gt_of_ne (div_ne_zero h₁ ht) with h' | h'
    · exact (barred ht ha hx hy hf hp h' hw.1 (hd.trans h) h).elim
    · exact h'
  · rcases lt_or_gt_of_ne (div_ne_zero h₂ ht') with h' | h'
    · refine (barred ht' hc hx hy (flip_fit hg) hp h' hw.2 ?_ ?_).elim
      · simpa [depth, add_comm] using hd.trans h
      · simpa [depth, add_comm] using h
    · exact h'

private theorem endpoint_mem {e : D} (hn : l ≠ []) (h : e ∈ path c l a) :
    e.1 ∈ l ∨ e.2 ∈ l := by
  induction l generalizing c with
  | nil => contradiction
  | cons z l ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inr List.mem_cons_self
    cases l with
    | nil =>
      rw [path, List.mem_singleton] at h'
      simp [h']
    | cons y r =>
      exact (ih (by simp) h').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem at_end (ht : turn a b c ≠ 0) :
    wt a b c a = 0 ∧ wt c b a a = 1 ∧ depth a b c a = 1 := by
  have hz : turn a b a = 0 := turn_on_segment (left_mem_segment ℝ a b)
  simp [depth, wt, hz, rev_turn a b c, ht]

private theorem select_end {p : V} {f : (V) → ℝ}
    (h : p ∈ segment ℝ x y) (hx : p ≠ x) (hy : p ≠ y)
    (he : ∀ u v : ℝ, u + v = 1 → f (u • x + v • y) = u * f x + v * f y)
    (hm : x ∈ l ∨ y ∈ l) (hl : x ∉ l → f p ≤ f x) (hr : y ∉ l → f p ≤ f y) :
    (x ∈ l ∧ f x ≤ f p) ∨ (y ∈ l ∧ f y ≤ f p) := by
  obtain ⟨u, v, hu, hv, huv, h'⟩ := h
  have h₁ : 0 < u := by
    rcases eq_or_lt_of_le hu with hu' | hu'
    · rw [← hu'] at huv h'
      simp only [zero_add] at huv
      exact (hy (by simpa [huv] using h'.symm)).elim
    · exact hu'
  have h₂ : 0 < v := by
    rcases eq_or_lt_of_le hv with hv' | hv'
    · rw [← hv'] at huv h'
      simp only [add_zero] at huv
      exact (hx (by simpa [huv] using h'.symm)).elim
    · exact hv'
  have he' := he u v huv
  rw [h'] at he'
  by_contra! hh
  have hx' : f p ≤ f x := if h : x ∈ l then (hh.1 h).le else hl h
  have hy' : f p ≤ f y := if h : y ∈ l then (hh.2 h).le else hr h
  have hm' := congrArg (fun t => t * f p) huv
  rcases hm with h | h
  · linarith only [he', hm', mul_lt_mul_of_pos_left (hh.1 h) h₁,
      mul_le_mul_of_nonneg_left hy' hv]
  · linarith only [he', hm', mul_lt_mul_of_pos_left (hh.2 h) h₂,
      mul_le_mul_of_nonneg_left hx' hu]

private structure Tip (k : ℝ) (a b c : V) (l : List (V)) : Prop where
  turn_ne : turn a b c ≠ 0
  left : height k b < height k a
  right : height k b < height k c
  rest : ∀ x ∈ l, height k b < height k x
  off : ∀ x ∈ l, turn a b x ≠ 0 ∧ turn c b x ≠ 0
  clean : Clear (edges (a :: b :: c :: l))

variable {k : ℝ}

private theorem Tip.locate (h : Tip k a b c l) (hn : l ≠ []) {p : V} {e : D}
    (he : e ∈ path c l a) (hp : p ∈ segment ℝ e.1 e.2)
    (hw : within a b c p) (hd : depth a b c p ≤ 1) :
    ∃ x ∈ l, within a b c x ∧ depth a b c x ≤ depth a b c p := by
  have ht := h.turn_ne
  have ht' : turn c b a ≠ 0 := by rw [rev_turn]; exact neg_ne_zero.mpr ht
  have hel (z : V) (hz : z ∈ c :: a :: l) : height k b < height k z ∧
      (z ∉ l → depth a b c p ≤ depth a b c z) := by
    rcases List.mem_cons.mp hz with rfl | h'
    · exact ⟨h.right, fun _ => by simpa [depth, (at_end ht').1, (at_end ht').2] using hd⟩
    rcases List.mem_cons.mp h' with rfl | h''
    · exact ⟨h.left, fun _ => by rw [(at_end ht).2.2]; exact hd⟩
    · exact ⟨h.rest _ h'', fun h₀ => (h₀ h'').elim⟩
  have h₁ := hel _ (ends he).1
  have h₂ := hel _ (ends he).2
  have hc := h.clean
  rw [edges_cons, path, path] at hc
  have ha := hc (a, b) (by simp) e (by simp [he])
  have hb := hc (b, c) (by simp) e (by simp [he])
  by_cases h₀ : p ∈ l
  · exact ⟨p, h₀, hw, le_rfl⟩
  have hne (z : V) (hz : z ∈ c :: a :: l) : p ≠ z := by
    rintro rfl
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact (ne_of_gt hw.2) (at_end ht').1
    rcases List.mem_cons.mp hz' with rfl | hz''
    · exact (ne_of_gt hw.1) (at_end ht).1
    exact h₀ hz''
  rcases select_end (f := depth a b c) hp (hne _ (ends he).1) (hne _ (ends he).2)
      (fun _ _ hu => depth_mix hu _ _ _ _ _) (endpoint_mem hn he) h₁.2 h₂.2 with
    ⟨hx, hg⟩ | ⟨hy, hg⟩
  · exact ⟨_, hx, interior ht h.left h.right h₁.1 h₂.1 ha hb hp
      (h.off _ hx).1 (h.off _ hx).2 hw hg hd, hg⟩
  · rw [segment_symm] at hp
    exact ⟨_, hy, interior ht h.left h.right h₂.1 h₁.1 (flip_fit ha.symm).symm
      (flip_fit hb.symm).symm hp (h.off _ hy).1 (h.off _ hy).2 hw hg hd, hg⟩

/-- No three distinct points in the list have zero signed area. -/
def General (l : List (V)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x ≠ y → x ≠ z → y ≠ z → turn x y z ≠ 0

/-- Noncollinearity on distinct triples passes to any subcollection. -/
theorem General.subset (h : General l) (hr : r ⊆ l) : General r :=
  fun x hx y hy z hz => h x (hr hx) y (hr hy) z (hr hz)

private theorem vertex_end (hg : General l) (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l)
    (h : z ∈ segment ℝ x y) : z = x ∨ z = y := by
  by_cases hxy : x = y
  · rw [hxy, segment_same, Set.mem_singleton_iff] at h
    exact Or.inr h
  by_contra! hn
  apply hg x hx y hy z hz hxy hn.1.symm hn.2.symm
  exact turn_on_segment h

private theorem meet_at_end (hg : General l) (ha : a ∈ l) (hb : b ∈ l)
    (hx : x ∈ l) (hy : y ∈ l)
    (h : ∀ z ∈ segment ℝ a b, z ≠ a → z ≠ b → z ∉ segment ℝ x y) : Fits (a, b) (x, y) := by
  right; right
  intro z hz hz'
  have he : z = a ∨ z = b := by
    by_contra! hn
    exact h z hz hn.1 hn.2 hz'
  exact ⟨he, vertex_end hg hx hy (he.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)) hz'⟩

private theorem Tip.above_rest (h : Tip k a b c l) {e : D} (he : e ∈ path c l a)
    {p : V} (hp : p ∈ segment ℝ e.1 e.2) : height k b < height k p := by
  have aux (x : V) (hx : x ∈ c :: a :: l) : height k b < height k x := by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.right
    rcases List.mem_cons.mp hx' with rfl | hx''
    · exact h.left
    exact h.rest _ hx''
  exact above (aux _ (ends he).1) (aux _ (ends he).2) hp

private def vacant (a b c : V) (l : List (V)) :=
  ∀ p ∈ l, within a b c p → 1 < depth a b c p

private theorem Tip.free (h : Tip k a b c l) (hn : l ≠ []) (hv : vacant a b c l)
    {e : D} (he : e ∈ path c l a) {p : V} (hw : within a b c p) (hd : depth a b c p ≤ 1) :
    p ∉ segment ℝ e.1 e.2 := by
  intro hp
  obtain ⟨x, hx, hw', hd'⟩ := h.locate hn he hp hw hd
  exact (hv x hx hw').not_ge (hd'.trans hd)

private theorem wt_far (ht : turn a b c ≠ 0) : wt a b c c = 1 :=
  div_self ht

private theorem wt_base (a b c : V) : wt a b c b = 0 := by
  have h : turn a b b = 0 := turn_on_segment (right_mem_segment ℝ a b)
  simp [wt, h]

private theorem Tip.chord (h : Tip k a b c l) (hn : l ≠ []) (hv : vacant a b c l)
    (hg : General (a :: b :: c :: l)) : Clear (edges (a :: c :: l)) := by
  have hc := h.clean
  rw [edges_cons, path, path] at hc
  rw [edges_cons, path]
  have h' : Clear (path c l a) := hc.subset (by intro e he; simp [he])
  apply h'.cons
  intro e he
  have hm : c :: a :: l ⊆ a :: b :: c :: l := by
    intro x hx
    simp only [List.mem_cons] at hx ⊢
    tauto
  apply meet_at_end hg (by simp) (by simp) (hm (ends he).1) (hm (ends he).2)
  intro p hp hpa hpc
  obtain ⟨u, v, hu, hv', huv, rfl⟩ :=
    mem_openSegment_of_ne_left_right hpa.symm hpc.symm hp
  have ht' : turn c b a ≠ 0 := by rw [rev_turn]; exact neg_ne_zero.mpr h.turn_ne
  apply h.free hn hv he
  · simp [within, wt_mix huv, (at_end h.turn_ne).1, (at_end ht').1,
      wt_far h.turn_ne, wt_far ht', hu, hv']
  · simp [depth, wt_mix huv, (at_end h.turn_ne).1, (at_end ht').1, wt_far h.turn_ne,
      wt_far ht', add_comm v u, huv]

private theorem ray_wt (ht : turn a b c ≠ 0) (t : ℝ) :
    wt a b c (probe a b c t) = (1 - t) / 2 := by
  rw [wt, div_eq_iff ht]
  simp only [turn_eq, term, probe]
  ring

private theorem Tip.sign (h : Tip k a b c l) (hn : l ≠ []) (hv : vacant a b c l)
    (hf : Filled s (a :: c :: l)) : 0 ≤ s * turn a b c := by
  apply ear_sign hf
  intro e he t ht hm
  by_cases ht' : 1 ≤ t
  · exact (h.above_rest he hm).not_ge (ray_above h.left h.right ht')
  have h₁ := ray_wt h.turn_ne t
  have h₂ := ray_wt (show turn c b a ≠ 0 by rw [rev_turn]; exact neg_ne_zero.mpr h.turn_ne) t
  rw [show probe c b a t = probe a b c t by simp [probe, add_comm]] at h₂
  exact h.free hn hv he (by unfold within; rw [h₁, h₂]; constructor <;> linarith)
    (by unfold depth; rw [h₁, h₂]; linarith) hm

private theorem Tip.choose (h : Tip k a b c l) (hg : General (a :: b :: c :: l))
    (hv : ¬vacant a b c l) : ∃ p ∈ l, within a b c p ∧
      ∀ e ∈ edges (a :: b :: c :: l), Fits (b, p) e := by
  classical
  let S := l.toFinset.filter (within a b c)
  unfold vacant at hv
  push Not at hv
  obtain ⟨q, hq, hq', hq''⟩ := hv
  have hS : q ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hq'⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (depth a b c) ⟨q, hS⟩
  obtain ⟨hpl, hw⟩ := Finset.mem_filter.mp hp
  have hp' := List.mem_toFinset.mp hpl
  have hd := (hmin q hS).trans hq''
  refine ⟨p, hp', hw, ?_⟩
  rw [edges_cons, path, path]
  intro e he
  have hem : e.1 ∈ a :: b :: c :: l ∧ e.2 ∈ a :: b :: c :: l := by
    have hm : e ∈ path a (b :: c :: l) a := he
    simpa using ends hm
  apply meet_at_end hg (by simp) (by simp [hp']) hem.1 hem.2
  intro z hz hzb hzp hz'
  obtain ⟨u, v, hu, hv, huv, rfl⟩ :=
    mem_openSegment_of_ne_left_right hzb.symm hzp.symm hz
  have hw' : within a b c (u • b + v • p) := by
    simp only [within, wt_mix huv, wt_base, mul_zero, zero_add]
    exact ⟨mul_pos hv hw.1, mul_pos hv hw.2⟩
  have hd' : depth a b c (u • b + v • p) < depth a b c p := by
    have hpos := add_pos hw.1 hw.2
    simp only [depth, wt_mix huv, wt_base, mul_zero, zero_add]
    linarith only [mul_lt_mul_of_pos_right (show v < 1 by linarith) hpos]
  rcases List.mem_cons.mp he with rfl | he'
  · obtain ⟨i, j, _, _, hi, he⟩ := hz'
    have hw₀ := hw'.1
    rw [← he, wt_mix hi] at hw₀
    simp [(at_end h.turn_ne).1, wt_base] at hw₀
  rcases List.mem_cons.mp he' with rfl | he''
  · obtain ⟨i, j, _, _, hi, he⟩ := hz'
    have hw₀ := hw'.2
    rw [← he, wt_mix hi] at hw₀
    have ht' : turn c b a ≠ 0 := by rw [rev_turn]; exact neg_ne_zero.mpr h.turn_ne
    simp [(at_end ht').1, wt_base] at hw₀
  obtain ⟨x, hx, hx', hel⟩ := h.locate (List.ne_nil_of_mem hp') he'' hz' hw' (hd'.le.trans hd)
  exact (hmin x (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hx'⟩)).not_gt
    (hel.trans_lt hd')

private theorem new_sign (hs : s = 1 ∨ s = -1) (ht : turn a b c ≠ 0)
    (hs' : 0 ≤ s * turn a b c) : 0 < s * turn a b c :=
  hs'.lt_of_ne (Ne.symm (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) ht))

private theorem sub_sign (h : Filled s (a :: b :: c :: l))
    (hm : ∀ x ∈ c :: a :: l, height k b < height k x) :
    0 ≤ s * turn a b c := by
  apply corner_sign h
  intro e he t ht hp
  exact (above (hm _ (ends he).1) (hm _ (ends he).2) hp).not_ge
    (ray_above (hm a (by simp)) (hm c (by simp)) ht)

private theorem split_clear {p : V} (h : Clear (edges (a :: b :: c :: (l ++ p :: r))))
    (he : ∀ e ∈ edges (a :: b :: c :: (l ++ p :: r)), Fits (b, p) e) :
    Clear (edges (b :: c :: (l ++ [p]))) ∧ Clear (edges (a :: b :: p :: r)) := by
  have h₁ := h.cons he
  have h₂ := h.cons (e := (p, b)) (fun e hh => flip_fit (he e hh))
  rw [edges_cons, path, path, path_split] at h₁ h₂
  rw [edges_cons, path, path_split, path, edges_cons, path, path]
  constructor
  · apply h₂.subset
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil] at hx ⊢
    tauto
  · apply h₁.subset
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto

private theorem join_at {p : V}
    (h₁ : Filled s (b :: c :: (l ++ [p]))) (h₂ : Filled s (a :: b :: p :: r)) :
    Filled s (a :: b :: c :: (l ++ p :: r)) := by
  have hc := filled_iff.mp (show Filled s (b :: ((c :: l) ++ [p])) from h₁)
  have ha : Filled s ((p :: r) ++ [a, b]) := Filled.rotate (l := [a, b]) (r := p :: r) h₂
  have hf : Fill s p (r ++ [a]) b := filled_iff.mp (by simpa using ha)
  have h := glue hc hf
  apply Filled.rotate (l := b :: c :: (l ++ p :: r)) (r := [a])
  simpa using h

private theorem Tip.combine {p : V} {u v : ℝ} (h : Tip k a b c (l ++ p :: r))
    (hw : within a b c p) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h₁ : Filled u (b :: c :: (l ++ [p]))) (h₂ : Filled v (a :: b :: p :: r)) :
    Filled u (a :: b :: c :: (l ++ p :: r)) := by
  have hp := h.rest p (by simp)
  have hleft : 0 ≤ u * turn p b c := by
    apply sub_sign (k := k) (a := p) (b := b) (c := c) (l := l)
    · exact Filled.rotate (l := b :: c :: l) (r := [p]) h₁
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.right
    rcases List.mem_cons.mp hx' with rfl | hx''
    · exact hp
    exact h.rest _ (by simp [hx''])
  have hright : 0 ≤ v * turn a b p := by
    apply sub_sign (k := k) h₂
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hp
    rcases List.mem_cons.mp hx' with rfl | hx''
    · exact h.left
    exact h.rest _ (by simp [hx''])
  have hl : 0 < turn p b c / turn a b c := by
    have hh := hw.2
    unfold wt at hh
    rw [rev_turn p b c, rev_turn a b c, neg_div_neg_eq] at hh
    exact hh
  have hr : 0 < turn a b p / turn a b c := hw.1
  have he : u = v := by
    rcases div_pos_iff.mp hl with ⟨h₀, h⟩ | ⟨h₀, h⟩ <;>
      rcases div_pos_iff.mp hr with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | rfl | linarith
  subst v
  exact join_at h₁ h₂

private theorem separated (l : List (V)) :
    ∃ k : ℝ, ∀ x ∈ l, ∀ y ∈ l, height k x = height k y → x = y := by
  classical
  let slopes := (l.toFinset ×ˢ l.toFinset).image
    (fun e => (e.2.1 - e.1.1) / (e.1.2 - e.2.2))
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨k, hk⟩ := slopes.exists_notMem
  refine ⟨k, ?_⟩
  intro x hx y hy he
  unfold height at he
  by_cases h : x.2 = y.2
  · rw [h] at he
    exact Prod.ext (by linarith) h
  apply (hk _).elim
  apply Finset.mem_image.mpr
  refine ⟨(x, y), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr hy⟩,
    ?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)

private theorem minimal (l : List (V)) (hn : l ≠ []) :
    ∃ k : ℝ, ∃ b ∈ l, ∀ x ∈ l, b ≠ x → height k b < height k x := by
  classical
  obtain ⟨k, hk⟩ := separated l
  obtain ⟨x, hx⟩ := l.exists_mem_of_ne_nil hn
  obtain ⟨b, hb, hm⟩ := l.toFinset.exists_min_image (height k) ⟨x, List.mem_toFinset.mpr hx⟩
  refine ⟨k, b, List.mem_toFinset.mp hb, fun y hy hn' => ?_⟩
  exact (hm y (List.mem_toFinset.mpr hy)).lt_of_ne
    (fun h => hn' (hk _ (List.mem_toFinset.mp hb) _ hy h))

private theorem expose_tip (hn : 3 ≤ l.length) (hd : l.Nodup) (hg : General l)
    (hc : Clear (edges l)) :
    ∃ a b c m k, List.IsRotated l (a :: b :: c :: m) ∧ Tip k a b c m := by
  obtain ⟨k, b, hb, hmin⟩ := minimal l (by intro he; simp [he] at hn)
  obtain ⟨r, t, rfl⟩ := List.append_of_mem hb
  have hrot : List.IsRotated (r ++ b :: t) (b :: (t ++ r)) :=
    List.isRotated_append (l := r) (l' := b :: t)
  have hl := hrot.perm.length_eq
  obtain ⟨c, m, he⟩ := List.exists_cons_of_ne_nil (l := t ++ r)
    (by intro h; rw [h] at hl; simp only [List.length_cons, List.length_nil] at hl; omega)
  rw [he] at hrot hl
  obtain ⟨m, a, rfl⟩ := (List.eq_nil_or_concat m).resolve_left
    (by intro h; rw [h] at hl; simp only [List.length_cons, List.length_nil] at hl; omega)
  rw [List.concat_eq_append] at hrot
  have hrot' := hrot.trans (List.isRotated_append (l := b :: c :: m) (l' := [a]))
  change List.IsRotated _ (a :: b :: c :: m) at hrot'
  refine ⟨a, b, c, m, k, hrot', ?_⟩
  have hg' := hg.subset hrot'.perm.symm.subset
  have hd' := hrot'.perm.nodup hd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd'
  obtain ⟨⟨hab, hac, ham⟩, ⟨hbc, hbm⟩, hcm, _⟩ := hd'
  have hlt (x : V) (hx : x ∈ a :: b :: c :: m) :=
    hmin x (hrot'.mem_iff.mpr hx)
  refine ⟨hg' a (by simp) b (by simp) c (by simp) hab hac hbc,
    hlt a (by simp) (Ne.symm hab), hlt c (by simp) hbc, ?_, ?_, ?_⟩
  · intro x hx
    exact hlt x (by simp [hx]) (by rintro rfl; contradiction)
  · intro x hx
    have na : a ≠ x := by rintro rfl; contradiction
    have nb : b ≠ x := by rintro rfl; contradiction
    have nc : c ≠ x := by rintro rfl; contradiction
    exact ⟨hg' a (by simp) b (by simp) x (by simp [hx]) hab na nb,
      hg' c (by simp) b (by simp) x (by simp [hx]) (Ne.symm hbc) nc nb⟩
  · obtain ⟨n, hn⟩ := hrot'
    rw [← hn]
    exact hc.subset (rotate _ _).subset

private theorem Tip.solve (h : Tip k a b c l) (hd : (a :: b :: c :: l).Nodup)
    (hg : General (a :: b :: c :: l))
    (ih : ∀ m : List (V), m.length < l.length + 3 → 3 ≤ m.length →
      m.Nodup → General m → Clear (edges m) →
      ∃ s, (s = 1 ∨ s = -1) ∧ Filled s m) :
    ∃ s, (s = 1 ∨ s = -1) ∧ Filled s (a :: b :: c :: l) := by
  by_cases hn : l = []
  · subst l
    obtain ⟨s, hs, ht⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * turn a b c := by
      rcases lt_or_gt_of_ne h.turn_ne with ht | ht
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by simpa⟩
    exact ⟨_, hs, a, [b], c, rfl, Fill.split (.nil _ _) (.nil _ _) ht⟩
  by_cases hv : vacant a b c l
  · have sub : (a :: c :: l).Sublist (a :: b :: c :: l) :=
      (List.Sublist.cons _ (List.Sublist.refl _)).cons_cons _
    obtain ⟨s, hs, hf⟩ := ih (a :: c :: l) (by simp)
      (by have := List.length_pos_of_ne_nil hn; simp; omega)
      (sub.nodup hd) (hg.subset sub.subset) (h.chord hn hv hg)
    have ht := new_sign hs h.turn_ne (h.sign hn hv hf)
    have hh : Fill s c l a := filled_iff.mp (shift hf)
    exact ⟨s, hs, glue (Fill.split (.nil _ _) (.nil _ _) ht) hh⟩
  obtain ⟨p, hp, hw, he⟩ := h.choose hg hv
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hp
  obtain ⟨hc, hc'⟩ := split_clear h.clean he
  have sub : (b :: c :: (u ++ [p])).Sublist (a :: b :: c :: (u ++ p :: v)) :=
    List.Sublist.cons _ (((List.singleton_sublist.mpr List.mem_cons_self).append_left u).cons_cons
      c |>.cons_cons b)
  have sub' : (a :: b :: p :: v).Sublist (a :: b :: c :: (u ++ p :: v)) :=
    ((List.sublist_append_right u (p :: v)).cons c).cons_cons b |>.cons_cons a
  obtain ⟨s, hs, hf⟩ := ih _ (by simp) (by simp) (sub.nodup hd)
    (hg.subset sub.subset) hc
  obtain ⟨s', hs', hf'⟩ := ih _ (by simp) (by simp) (sub'.nodup hd)
    (hg.subset sub'.subset) hc'
  exact ⟨_, hs, h.combine hw hs hs' hf hf'⟩

/-- A clear polygon with at least three distinct vertices, no repetitions
and no collinear triples admits a recursive triangulation with a common
orientation, either `1` or `-1`. -/
theorem triangulate (hn : 3 ≤ l.length) (hd : l.Nodup) (hg : General l)
    (hc : Clear (edges l)) : ∃ s, (s = 1 ∨ s = -1) ∧ Filled s l := by
  induction l using WellFounded.induction (measure (List.length (α := V))).wf with
  | h l ih =>
    obtain ⟨a, b, c, m, k, hr, ht⟩ := expose_tip hn hd hg hc
    have hlen : l.length = m.length + 3 := hr.perm.length_eq
    obtain ⟨s, hs, hf⟩ := ht.solve (hr.perm.nodup hd) (hg.subset hr.perm.symm.subset)
      (fun p hp => ih p (show p.length < l.length by rwa [hlen]))
    refine ⟨s, hs, ?_⟩
    obtain ⟨n, he⟩ := hr.symm
    rw [← he, List.rotate_eq_drop_append_take_mod]
    apply Filled.rotate
    rwa [List.take_append_drop]

/-- Signed twice area of a path closed by the edge from `b` to `a`. -/
def area (a : V) (l : List (V)) (b : V) := total (path a l b) + term (b, a)

/-- Closing the displayed path gives the shoelace sum of its cyclic list. -/
theorem area_eq (a b : V) (l : List (V)) :
    area a l b = total (edges (a :: (l ++ [b]))) := by
  rw [edges_cons, path_split, path]
  simp [area, total]

/-- A single segment traversed both ways contributes zero. -/
theorem area_nil (a b : V) : area a [] b = 0 := by
  simp [area, path, total, term]
  ring

/-- Cutting at the vertex of the triangle incident to the closing edge adds
the signed areas of the two paths and the triangle, all doubled. -/
theorem area_split (a b c : V) (l r : List (V)) :
    area a (l ++ b :: r) c = area a l b + area b r c + turn a b c := by
  unfold area
  rw [path_split]
  simp [total, turn_eq, term]
  ring

/-- In a triangulated path the signed twice area has the weak sign of
the common orientation. -/
theorem Fill.area_sign (h : Fill s a l b) : 0 ≤ s * area a l b := by
  induction h with
  | nil => simp [area_nil]
  | split _ _ ht h₁ h₂ =>
    rw [area_split, mul_add, mul_add]
    exact add_nonneg (add_nonneg h₁ h₂) ht.le

/-- When all intermediate vertices are strictly to the right of the
directed closing edge, a nonempty triangulated path has orientation
`-1` if the common sign is either `1` or `-1`. -/
theorem Fill.clockwise (h : Fill s a l b) (hs : s = 1 ∨ s = -1) (hn : l ≠ [])
    (hr : ∀ x ∈ l, turn b a x < 0) : s = -1 := by
  rcases hs with rfl | rfl
  · cases h with
    | nil => contradiction
    | @split x y z u v _ _ ht =>
      have hh := hr y (by simp)
      rw [turn_cycle] at hh
      linarith
  · rfl

/-- For a clear list of at least three distinct vertices in general position,
if all vertices after `a` and `b` lie strictly to the right of the first
edge, there is a clockwise triangulation based at that edge from `a` to `b`. -/
theorem clockwise (hn : l ≠ []) (hd : (a :: b :: l).Nodup)
    (hg : General (a :: b :: l)) (hc : Clear (edges (a :: b :: l)))
    (hr : ∀ x ∈ l, turn a b x < 0) : Fill (-1) b l a := by
  have hl := List.length_pos_of_ne_nil hn
  obtain ⟨s, hs, hf⟩ := triangulate (by simp; omega) hd hg hc
  have h : Fill s b l a := filled_iff.mp (shift hf)
  rwa [← h.clockwise hs hn hr]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Boundary
