/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
public import MathlibExt.Geometry.HippocratesLunes
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import MathlibExt.Geometry.Euclidean.TriangleShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Visibility in a maximal straight-line drawing

In a finite saturated drawing, along a continuous family of nonzero rays
avoiding the neighbors of the observer,
a first intersection with a nonincident edge cannot be an endpoint.
The reciprocal distance parameter on an edge is continuous on a closed
domain of directions. A strict maximum persists locally, so the same
edge is first on every ray in a preconnected family if any ray hits
a nonincident edge.
Sweeping an open half-plane then gives a neighbor on that side whenever
it contains a vertex.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Set Filter Topology
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm)

section Selection

variable {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Finite ι]

/-- For finitely many continuous scores on a preconnected space with
closed feasibility sets, a unique maximizing choice feasible throughout
a neighborhood of each parameter is constant. -/
theorem constant_choice (score : ι → X → ℝ) (dom : ι → Set X)
    (hc : ∀ i, Continuous (score i)) (hd : ∀ i, IsClosed (dom i)) (win : X → ι)
    (best : ∀ x j, x ∈ dom j → j ≠ win x → score j x < score (win x) x)
    (strict : ∀ x, dom (win x) ∈ 𝓝 x) (x y : X) : win x = win y := by
  suffices h : IsLocallyConstant win from h.apply_eq_of_preconnectedSpace x y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have near (j) : ∀ᶠ b in 𝓝 a, b ∈ dom j → j ≠ win a → score j b < score (win a) b := by
    by_cases hj : j = win a
    · exact Eventually.of_forall fun _ _ ne => (ne hj).elim
    by_cases ha : a ∈ dom j
    · filter_upwards [(hc j).continuousAt.eventually_lt (hc _).continuousAt (best a j ha hj)]
        with b hb
      exact fun _ _ => hb
    filter_upwards [(hd j).isOpen_compl.mem_nhds ha] with b hb
    exact fun h _ => (hb h).elim
  filter_upwards [eventually_all.mpr near, strict a] with b hb ha
  by_contra ne
  exact lt_asymm (hb (win b) (mem_of_mem_nhds (strict b)) ne) (best b _ ha (Ne.symm ne))

end Selection

/-- Points in the real coordinate plane. -/
abbrev Point := ℝ × ℝ

export MathlibExt.Geometry.HippocratesLunesWanted.Geometry.HippocratesLunes (det2)

/-- The point at parameter `t` on the line from `o` in direction `r`. -/
def ray (o r : Point) (t : ℝ) := o + t • r

/-- Linear interpolation from `a` to `b`. -/
def mix (a b : Point) (t : ℝ) := ray a (b - a) t

variable {o a b r z : Point} {t : ℝ}

/-- The coordinate definition of a closed segment is equivalent to
interpolation at a parameter in the unit interval. -/
theorem segment_iff : z ∈ Segment a b ↔ ∃ t ∈ Icc (0 : ℝ) 1, z = mix a b t := by
  constructor
  · rintro ⟨s, hs, hs', hx, hy⟩
    exact ⟨s, ⟨hs, hs'⟩, Prod.ext hx hy⟩
  rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
  exact ⟨s, hs, hs', rfl, rfl⟩

/-- Reversing the endpoints reverses the interpolation parameter,
by `AffineMap.lineMap_apply_one_sub`. -/
theorem mix_swap (a b : Point) (t : ℝ) : mix a b t = mix b a (1 - t) := by
  simpa only [AffineMap.lineMap_apply_module', mix, ray, add_comm] using
    (AffineMap.lineMap_apply_one_sub b a t).symm

/-- Cyclic permutation preserves signed double area, by
`MathlibExt.Complex.signedArea2_cyclic` on the coordinate pairs. -/
theorem turn_rot (a b z : Point) : turn a b z = turn b z a :=
  (MathlibExt.Complex.signedArea2_cyclic ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ⟨z.1, z.2⟩).symm

/-- Exchanging the last two points negates signed double area, by cyclic
permutation and `Jung.ori'_swap`. -/
theorem turn_swap (a b z : Point) : turn a b z = -turn a z b := by
  rw [turn_rot a b z, MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung.ori'_swap,
    ← turn_rot a z b]

/-- Signed double area is affine in its final argument. -/
theorem turn_mix (o z a b : Point) (t : ℝ) :
    turn o z (mix a b t) = (1 - t) * turn o z a + t * turn o z b := by
  simp [turn, mix, ray]
  ring

/-- First coordinate of `r` in the ordered basis of directions
from `o` to `a` and `b`, set to zero if that basis is singular. -/
def left (o a b r : Point) := det2 r (b - o) / turn o a b

/-- Second coordinate of `r` in the ordered basis of directions
from `o` to `a` and `b`, set to zero if that basis is singular. -/
def right (o a b r : Point) := det2 (a - o) r / turn o a b

/-- The reciprocal intersection parameter on the supporting line,
with value zero for a parallel direction or a singular basis. -/
def score (o a b r : Point) := left o a b r + right o a b r

/-- On a nonsingular pair of directions the two coefficients recover the vector. -/
theorem resolve (hd : turn o a b ≠ 0) (r : Point) :
    left o a b r • (a - o) + right o a b r • (b - o) = r := by
  ext <;> simp only [left, right, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> field_simp <;>
    simp only [turn, det2, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- A positive ray parameter hits a segment with noncollinear endpoints
relative to the observer exactly when both coordinates are nonnegative
and the parameter times their sum is one. -/
theorem hit_iff (hd : turn o a b ≠ 0) (ht : 0 < t) :
    ray o r t ∈ Segment a b ↔ 0 ≤ left o a b r ∧ 0 ≤ right o a b r ∧
      t * score o a b r = 1 := by
  constructor
  · intro h
    obtain ⟨s, hs, hu, hx, hy⟩ := h
    change o.1 + t * r.1 = _ at hx
    change o.2 + t * r.2 = _ at hy
    have hl : t * left o a b r = 1 - s := by
      rw [left, ← mul_div_assoc, div_eq_iff hd]
      simp only [turn, det2, Prod.fst_sub, Prod.snd_sub]
      linear_combination (b.2 - o.2) * hx - (b.1 - o.1) * hy
    have hr : t * right o a b r = s := by
      rw [right, ← mul_div_assoc, div_eq_iff hd]
      simp only [turn, det2, Prod.fst_sub, Prod.snd_sub]
      linear_combination (a.1 - o.1) * hy - (a.2 - o.2) * hx
    exact ⟨nonneg_of_mul_nonneg_right (hl.symm ▸ sub_nonneg.mpr hu) ht,
      nonneg_of_mul_nonneg_right (hr.symm ▸ hs) ht, by rw [score, mul_add, hl, hr]; ring⟩
  rintro ⟨hl, hr, h⟩
  rw [score, mul_add] at h
  have he := resolve hd r
  refine ⟨t * right o a b r, mul_nonneg ht.le hr, by linarith [mul_nonneg ht.le hl], ?_, ?_⟩
  · have hx := congrArg Prod.fst he
    change left o a b r * (a.1 - o.1) + right o a b r * (b.1 - o.1) = r.1 at hx
    change o.1 + t * r.1 = _
    linear_combination (a.1 - o.1) * h - t * hx
  · have hy := congrArg Prod.snd he
    change left o a b r * (a.2 - o.2) + right o a b r * (b.2 - o.2) = r.2 at hy
    change o.2 + t * r.2 = _
    linear_combination (a.2 - o.2) * h - t * hy

/-- Nonnegative coefficients in a nonsingular pair of directions
give a hit at the reciprocal score whenever the ray is nonzero. -/
theorem hit (hd : turn o a b ≠ 0) (hr : r ≠ 0)
    (hl : 0 ≤ left o a b r) (hu : 0 ≤ right o a b r) :
    0 < (score o a b r)⁻¹ ∧ ray o r (score o a b r)⁻¹ ∈ Segment a b := by
  have h : 0 < score o a b r := by
    by_contra! hn
    unfold score at hn
    have e := resolve hd r
    rw [show left o a b r = 0 by linarith, show right o a b r = 0 by linarith,
      zero_smul, zero_smul, zero_add] at e
    exact hr e.symm
  exact ⟨inv_pos.mpr h, (hit_iff hd (inv_pos.mpr h)).mpr ⟨hl, hu, inv_mul_cancel₀ h.ne'⟩⟩

/-- A positive-parameter hit away from both endpoints has positive coordinates
in the nonsingular basis of directions to the endpoints. -/
theorem strict_hit (hd : turn o a b ≠ 0) (ht : 0 < t)
    (h : ray o r t ∈ Segment a b) (ha : ray o r t ≠ a) (hb : ray o r t ≠ b) :
    0 < left o a b r ∧ 0 < right o a b r := by
  obtain ⟨hl, hu, e⟩ := (hit_iff hd ht).mp h
  rw [score, mul_add] at e
  have he := resolve hd r
  constructor
  · refine hl.lt_of_ne fun hz => hb ?_
    rw [← hz, mul_zero, zero_add] at e
    rw [← hz, zero_smul, zero_add] at he
    rw [ray, ← he, smul_smul, e, one_smul, add_sub_cancel]
  · refine hu.lt_of_ne fun hz => ha ?_
    rw [← hz, mul_zero, add_zero] at e
    rw [← hz, zero_smul, add_zero] at he
    rw [ray, ← he, smul_smul, e, one_smul, add_sub_cancel]

variable {V : Type*} {G : SimpleGraph V} {p : V → Point} {v w x y : V}

/-- An injective placement with no collinear triple of distinct vertices. -/
structure General (p : V → Point) : Prop where
  /-- Distinct vertices have distinct images. -/
  inj : Function.Injective p
  /-- Each triple of distinct vertices has nonzero signed area. -/
  pos : ∀ ⦃a b c⦄, a ≠ b → a ≠ c → b ≠ c → turn (p a) (p b) (p c) ≠ 0

/-- Closed segments of different edges meet only at common endpoints. -/
def Clear (p : V → Point) (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → ({a, b} : Set V) ≠ {c, d} →
    Segment (p a) (p b) ∩ Segment (p c) (p d) ⊆
      ({p a, p b} : Set Point) ∩ {p c, p d}

/-- A crossing-free drawing in general position where every missing
edge between distinct vertices is blocked in its interior by an edge
with disjoint endpoints. -/
structure Saturated (p : V → Point) (G : SimpleGraph V) : Prop extends General p where
  /-- The original edges do not cross. -/
  clear : Clear p G
  /-- Every missing edge between distinct labels has an interior
  obstruction from an edge disjoint in labels. -/
  block : ∀ ⦃a b⦄, a ≠ b → ¬ G.Adj a b →
    ∃ x y, G.Adj x y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, mix (p a) (p b) t ∈ Segment (p x) (p y)

namespace Saturated

/-- An edge oriented so that the observer lies strictly to its left. -/
abbrev Screen (p : V → Point) (G : SimpleGraph V) (v : V) :=
  {e : V × V // G.Adj e.1 e.2 ∧ 0 < turn (p v) (p e.1) (p e.2)}

/-- Reciprocal parameter on the supporting line of an oriented edge, zero for parallel rays. -/
def value (e : Screen p G v) (r : Point) :=
  score (p v) (p e.val.1) (p e.val.2) r

/-- Both ray coordinates relative to the oriented edge are nonnegative. -/
def fits (e : Screen p G v) (r : Point) :=
  0 ≤ left (p v) (p e.val.1) (p e.val.2) r ∧
    0 ≤ right (p v) (p e.val.1) (p e.val.2) r

/-- In a saturated drawing a positive hit on a nonincident edge yields a fitting
oriented edge with score reciprocal to the parameter. -/
theorem orient_block (h : Saturated p G) (he : G.Adj x y)
    (hx : v ≠ x) (hy : v ≠ y) (ht : 0 < t) (hz : ray (p v) r t ∈ Segment (p x) (p y)) :
    ∃ e : Screen p G v, fits e r ∧ t * value e r = 1 := by
  rcases (h.pos hx hy he.ne).lt_or_gt with hn | hp
  · rw [turn_swap, neg_lt_zero] at hn
    obtain ⟨l, u, f⟩ := (hit_iff hn.ne' ht).mp ((segment_comm _ _).subset hz)
    exact ⟨⟨(y, x), he.symm, hn⟩, ⟨l, u⟩, f⟩
  obtain ⟨l, u, f⟩ := (hit_iff hp.ne' ht).mp hz
  exact ⟨⟨(x, y), he, hp⟩, ⟨l, u⟩, f⟩

/-- In a saturated drawing a nonzero ray reaching a nonneighbor at positive
parameter meets an oriented edge strictly earlier. -/
theorem intercept (h : Saturated p G) (hr : r ≠ 0) (ht : 0 < t)
    (he : ray (p v) r t = p w) (hn : ¬ G.Adj v w) :
    ∃ e : Screen p G v, fits e r ∧ 1 < t * value e r := by
  have hw : v ≠ w := by
    rintro rfl
    have h0 : t • r = 0 := add_left_cancel (he.trans (add_zero _).symm)
    exact hr (by rw [← inv_smul_smul₀ ht.ne' r, h0, smul_zero])
  obtain ⟨i, j, hij, hi, hj, _, _, s, ⟨hs, hs'⟩, hz⟩ := h.block hw hn
  rw [← he] at hz
  unfold mix ray at hz
  rw [add_sub_cancel_left, smul_smul] at hz
  change ray (p v) r (s * t) ∈ _ at hz
  obtain ⟨e, hf, eq⟩ := h.orient_block hij hi hj (mul_pos hs ht) hz
  rw [mul_assoc] at eq
  exact ⟨e, hf, lt_of_mul_lt_mul_left (by rw [eq, mul_one]; exact hs') hs.le⟩

private theorem strict_best (h : Saturated p G) (hr : r ≠ 0)
    (gap : ∀ u, G.Adj v u → ∀ t : ℝ, 0 < t → ray (p v) r t ≠ p u)
    (e : Screen p G v) (hf : fits e r)
    (best : ∀ f : Screen p G v, fits f r → value f r ≤ value e r) :
    (0 < left (p v) (p e.val.1) (p e.val.2) r ∧
      0 < right (p v) (p e.val.1) (p e.val.2) r) ∧
    ∀ f : Screen p G v, fits f r → f ≠ e → value f r < value e r := by
  obtain ⟨ht, hz⟩ := hit e.property.2.ne' hr hf.1 hf.2
  change 0 < (value e r)⁻¹ at ht
  have eq := inv_mul_cancel₀ (inv_pos.mp ht).ne'
  have avoid (u : V) : ray (p v) r (value e r)⁻¹ ≠ p u := by
    intro he
    obtain ⟨f, hfit, hlt⟩ := h.intercept hr ht he fun ha => gap u ha _ ht he
    exact hlt.not_ge ((mul_le_mul_of_nonneg_left (best f hfit) ht.le).trans_eq eq)
  refine ⟨strict_hit e.property.2.ne' ht hz (avoid _) (avoid _), fun f hfit hn =>
    (best f hfit).lt_of_ne fun he => ?_⟩
  have hz' := (hit_iff f.property.2.ne' ht).mpr
    ⟨hfit.1, hfit.2, by change _ * value f r = _; rw [he, eq]⟩
  by_cases hd : ({e.val.1, e.val.2} : Set V) = {f.val.1, f.val.2}
  · rcases pair_eq_pair_iff.mp hd with ⟨a, b⟩ | ⟨a, b⟩
    · exact hn (Subtype.ext (Prod.ext a.symm b.symm))
    have hp := e.property.2
    rw [a, b, turn_swap, neg_pos] at hp
    exact hp.not_ge f.property.2.le
  exact (h.clear e.property.1 f.property.1 hd ⟨hz, hz'⟩).1.elim
    (avoid _) (avoid _)

variable [Finite V]

/-- For a continuous family of nonzero rays indexed by a preconnected space,
from a vertex and avoiding all its neighbors at positive parameters, in a
finite saturated drawing, if some oriented edge fits at one parameter, a
single edge maximizes the score among fitting edges at each parameter,
with both coordinates strictly positive. -/
theorem sweep {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (h : Saturated p G) (r : X → Point) (hc : Continuous r) (hr : ∀ s, r s ≠ 0)
    (gap : ∀ s u, G.Adj v u → ∀ t : ℝ, 0 < t → ray (p v) (r s) t ≠ p u)
    (s₀ : X) (start : ∃ e : Screen p G v, fits e (r s₀)) :
    ∃ e : Screen p G v, ∀ s,
      (0 < left (p v) (p e.val.1) (p e.val.2) (r s) ∧
        0 < right (p v) (p e.val.1) (p e.val.2) (r s)) ∧
      ∀ f : Screen p G v, fits f (r s) → value f (r s) ≤ value e (r s) := by
  classical
  let := Fintype.ofFinite (Screen p G v)
  let dom (e : Screen p G v) := {s | fits e (r s)}
  have cl (e : Screen p G v) : Continuous fun s =>
      left (p v) (p e.val.1) (p e.val.2) (r s) := by unfold left det2; fun_prop
  have cr (e : Screen p G v) : Continuous fun s =>
      right (p v) (p e.val.1) (p e.val.2) (r s) := by unfold right det2; fun_prop
  have closed (e) : IsClosed (dom e) :=
    (isClosed_le continuous_const (cl e)).inter (isClosed_le continuous_const (cr e))
  have choose (s : X) (hs : s ∈ ⋃ e, dom e) :
      ∃ e : Screen p G v, fits e (r s) ∧
        ∀ f : Screen p G v, fits f (r s) → value f (r s) ≤ value e (r s) := by
    let d := Finset.univ.filter fun e => s ∈ dom e
    obtain ⟨e, he⟩ := mem_iUnion.mp hs
    obtain ⟨f, hf, hb⟩ := d.exists_max_image (fun i => value i (r s))
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    exact ⟨f, (Finset.mem_filter.mp hf).2, fun i hi =>
      hb i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  have near (s : X) (e : Screen p G v) (hf : fits e (r s))
      (hb : ∀ f : Screen p G v, fits f (r s) → value f (r s) ≤ value e (r s)) :
      dom e ∈ 𝓝 s := by
    obtain ⟨hl, hu⟩ := (h.strict_best (hr s) (gap s) e hf hb).1
    filter_upwards [(isOpen_lt continuous_const (cl e)).mem_nhds hl,
      (isOpen_lt continuous_const (cr e)).mem_nhds hu] with t ht ht'
    exact ⟨le_of_lt ht, le_of_lt ht'⟩
  have op : IsOpen (⋃ e, dom e) := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    obtain ⟨e, hf, hb⟩ := choose s hs
    exact mem_of_superset (near s e hf hb) (subset_iUnion dom e)
  have full := IsClopen.eq_univ ⟨isClosed_iUnion_of_finite closed, op⟩
    ⟨s₀, mem_iUnion.mpr start⟩
  choose win hf hb using fun s => choose s (by rw [full]; trivial)
  refine ⟨win s₀, fun s => ?_⟩
  have hw := constant_choice (fun e s => value e (r s)) dom
    (fun e => (cl e).add (cr e)) closed win
    (fun t => (h.strict_best (hr t) (gap t) _ (hf t) (hb t)).2)
    (fun t => near t _ (hf t) (hb t)) s₀ s
  rw [hw]
  exact ⟨(h.strict_best (hr s) (gap s) _ (hf s) (hb s)).1, hb s⟩

private theorem zero_slope (a b : ℝ) (h : ∀ s : ℝ, 0 < a + s * b) : b = 0 := by
  by_contra hn
  have he := h (-a / b)
  rw [div_mul_cancel₀ _ hn, add_neg_cancel] at he
  exact lt_irrefl _ he

/-- In a finite saturated drawing, every open half-plane based at a vertex
that contains another vertex contains a neighbor of the first vertex. -/
theorem visible (h : Saturated p G) {d : Point} (hw : 0 < det2 d (p w - p v)) :
    ∃ u, G.Adj v u ∧ 0 < det2 d (p u - p v) := by
  by_contra! hn
  let r (s : ℝ) := p w - p v + s • d
  have hp (s : ℝ) : 0 < det2 d (r s) := by
    convert hw using 1
    simp [r, det2]
    ring
  have hr (s : ℝ) : r s ≠ 0 := fun e => by simpa [e, det2] using hp s
  have gap (s : ℝ) (u : V) (hu : G.Adj v u) (t : ℝ) (ht : 0 < t)
      (he : ray (p v) (r s) t = p u) : False := by
    apply (hn u hu).not_gt
    rw [← he, ray, add_sub_cancel_left]
    convert mul_pos ht (hp s) using 1
    simp [det2]
    ring
  obtain ⟨e, hf, _⟩ := h.intercept (v := v) (w := w) (hr 0) zero_lt_one
    (by simp [ray, r]) fun ha => hw.not_ge (hn w ha)
  obtain ⟨f, hb⟩ := h.sweep r (by unfold r; fun_prop) hr gap 0 ⟨e, hf⟩
  let a := p f.val.1 - p v
  let b := p f.val.2 - p v
  have l : det2 d b = 0 := by
    apply zero_slope (det2 (p w - p v) b)
    intro s
    have he : 0 < det2 (r s) b := (div_pos_iff_of_pos_right f.property.2).mp (hb s).1.1
    convert he using 1
    simp [det2, r]
    ring
  have u : det2 a d = 0 := by
    apply zero_slope (det2 a (p w - p v))
    intro s
    have he : 0 < det2 a (r s) := (div_pos_iff_of_pos_right f.property.2).mp (hb s).1.2
    convert he using 1
    simp [det2, r]
    ring
  have hz := resolve f.property.2.ne' d
  unfold left right at hz
  rw [l, u, zero_div, zero_smul, zero_add] at hz
  simp [← hz, det2] at hw

end Saturated

end SimpleGraph.PlanarGrid
