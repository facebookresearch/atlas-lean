/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Obstacle representations of planar graphs

The theorem `planarGraphObstacleNumberAboveOne_holds` uses two disjoint copies of an octahedral
graph with a vertex joined to the corners of each face. In any one-obstacle representation, the
segment joining the leftmost vertices of the two copies puts an obstacle point at or to the left
of one entire copy. The obstacle therefore avoids the interior of every edge triangle of that copy.

In the octahedral graph each opposite pair must then lie on a supporting line. After orienting
these three lines, consider the face formed by their first endpoints. The edges from its added
vertex impose incompatible orientation signs on the other three endpoints. Integer coordinates
and segment separation certify planarity of the two copies.


## Attribution
Source: Open Problem Garden, Obstacle number of planar graphs (node 37357; H. Alpert, C. Koch and J.
D. Laison), http://www.openproblemgarden.org/op/obstacle_number_of_planar_graphs. UnsolvedMath
record UM-00003119 (`OPG-37357`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.PlanarObstacleNumberTwoOpenGardenProblem37357Wanted

/-- `G` has an obstacle representation with `h` obstacles (Alpert-Koch-Laison, as stated by Berman
et al., Section 1): distinct points `p i` for the vertices and `h` connected sets in the plane such
that no obstacle meets the drawing of `G` (its vertex points and edge segments), while the segment
of every non-edge meets at least one obstacle. -/
def HasObstacleRepresentation {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ) : Prop :=
  ∃ (p : Fin n → ℝ × ℝ) (O : Fin h → Set (ℝ × ℝ)), Function.Injective p ∧
    (∀ k, IsConnected (O k)) ∧ (∀ k i, p i ∉ O k) ∧
    (∀ i j, G.Adj i j → ∀ k, Disjoint (segment ℝ (p i) (p j)) (O k)) ∧
    ∀ i j, i ≠ j → ¬ G.Adj i j → ∃ k, (segment ℝ (p i) (p j) ∩ O k).Nonempty

/-- The first question on the source page, with a positive answer: some planar graph has obstacle
number greater than `1`, i.e. has no obstacle representation with at most one obstacle. -/
def planarGraphObstacleNumberAboveOne : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsPlanar ∧ ∀ h ≤ 1, ¬ HasObstacleRepresentation G h

private abbrev Point := ℝ × ℝ

private def orient (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orient_cycle (a b c : Point) : orient a b c = orient b c a := by
  unfold orient
  ring

private theorem orient_swap (a b c : Point) : orient a c b = -orient a b c := by
  unfold orient
  ring

private theorem orient_sum (a b c z : Point) :
    orient b c z + orient c a z + orient a b z = orient a b c := by
  unfold orient
  ring

private theorem weights_fst (a b c z : Point) :
    orient b c z * a.1 + orient c a z * b.1 + orient a b z * c.1 = orient a b c * z.1 := by
  unfold orient
  ring

private theorem weights_snd (a b c z : Point) :
    orient b c z * a.2 + orient c a z * b.2 + orient a b z * c.2 = orient a b c * z.2 := by
  unfold orient
  ring

private theorem on_side {a b c z : Point} (h : 0 < orient a b c)
    (ha : 0 ≤ orient b c z) (hb : 0 ≤ orient c a z) (hc : orient a b z = 0) :
    z ∈ segment ℝ a b := by
  refine ⟨orient b c z / orient a b c, orient c a z / orient a b c,
    div_nonneg ha h.le, div_nonneg hb h.le, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq h.ne']
    linarith only [orient_sum a b c z, hc]
  · apply Prod.ext
    · change _ / _ * a.1 + _ / _ * b.1 = z.1
      field_simp
      linarith only [weights_fst a b c z, congrArg (· * c.1) hc]
    · change _ / _ * a.2 + _ / _ * b.2 = z.2
      field_simp
      linarith only [weights_snd a b c z, congrArg (· * c.2) hc]

-- The minimum of the three signed areas vanishes precisely on the triangle boundary.
private theorem triangle_exterior {a b c q r : Point} {O : Set Point}
    (h : 0 < orient a b c) (hO : IsPreconnected O) (hq : q ∈ O) (hr : r ∈ O)
    (hra : r.1 ≤ a.1) (hrb : r.1 ≤ b.1) (hrc : r.1 ≤ c.1)
    (hab : Disjoint (segment ℝ a b) O) (hbc : Disjoint (segment ℝ b c) O)
    (hca : Disjoint (segment ℝ c a) O) :
    orient b c q < 0 ∨ orient c a q < 0 ∨ orient a b q < 0 := by
  let f (z : Point) := min (orient b c z) (min (orient c a z) (orient a b z))
  have hf : Continuous f := by unfold f orient; fun_prop
  have hn (z : Point) (hz : z ∈ O) : f z ≠ 0 := by
    intro he
    have hnz : 0 ≤ f z := he.ge
    simp only [f, le_min_iff] at hnz
    obtain ⟨h₁, h₂, h₃⟩ := hnz
    rcases h₁.eq_or_lt with h₁ | h₁
    · exact Set.disjoint_left.mp hbc
        (on_side (by rwa [← orient_cycle a b c]) h₂ h₃ h₁.symm) hz
    rcases h₂.eq_or_lt with h₂ | h₂
    · exact Set.disjoint_left.mp hca
        (on_side (by rwa [orient_cycle c a b]) h₃ h₁.le h₂.symm) hz
    apply Set.disjoint_left.mp hab _ hz
    apply on_side h h₁.le h₂.le
    exact le_antisymm (le_of_not_gt fun hp => (ne_of_gt
      (lt_min h₁ (lt_min h₂ hp) : 0 < f z)) he) h₃
  have hfr : f r < 0 := by
    by_contra! hnon
    have hp := lt_of_le_of_ne hnon (hn r hr).symm
    simp only [f, lt_min_iff] at hp
    obtain ⟨h₁, h₂, h₃⟩ := hp
    have hz : orient b c r * (a.1 - r.1) + orient c a r * (b.1 - r.1) +
        orient a b r * (c.1 - r.1) = 0 := by
      linear_combination weights_fst a b c r - r.1 * orient_sum a b c r
    have hx₁ : a.1 = r.1 := by
      by_contra! hne
      nlinarith only [hz, mul_nonneg h₂.le (sub_nonneg.mpr hrb),
        mul_nonneg h₃.le (sub_nonneg.mpr hrc),
        mul_pos h₁ (sub_pos.mpr (lt_of_le_of_ne hra (Ne.symm hne)))]
    rw [hx₁, sub_self, mul_zero, zero_add] at hz
    have hx₂ : b.1 = r.1 := by
      by_contra! hne
      nlinarith only [hz, mul_nonneg h₃.le (sub_nonneg.mpr hrc),
        mul_pos h₂ (sub_pos.mpr (lt_of_le_of_ne hrb (Ne.symm hne)))]
    rw [hx₂, sub_self, mul_zero, zero_add] at hz
    have hx₃ := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h₃.ne')
    simp [orient, hx₁, hx₂, hx₃] at h
  by_contra! hnon
  obtain ⟨z, hz, he⟩ := hO.intermediate_value hr hq hf.continuousOn
    (show 0 ∈ Set.Icc (f r) (f q) from ⟨hfr.le, by simpa [f] using hnon⟩)
  exact hn z hz he

private theorem lineMap_of_orient_zero {a b v : Point} (hne : a ≠ b) (h : orient a b v = 0) :
    v ∈ Set.range (AffineMap.lineMap a b : ℝ → Point) := by
  unfold orient at h
  by_cases hx : b.1 = a.1
  · have hy : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr fun hy => hne (Prod.ext hx hy).symm
    have hv : v.1 = a.1 := by
      rw [hx, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact sub_eq_zero.mp (h.resolve_left hy)
    refine ⟨(v.2 - a.2) / (b.2 - a.2), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext
    · change (1 - _) * a.1 + _ * b.1 = v.1
      rw [hx, hv]
      ring
    · change (1 - _) * a.2 + _ * b.2 = v.2
      field_simp
      ring
  · refine ⟨(v.1 - a.1) / (b.1 - a.1), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext
    · change (1 - _) * a.1 + _ * b.1 = v.1
      field_simp [sub_ne_zero.mpr hx]
      ring
    · change (1 - _) * a.2 + _ * b.2 = v.2
      field_simp [sub_ne_zero.mpr hx]
      linarith only [h]

private structure Exterior {V : Type} (G : SimpleGraph V) where
  p : V → Point
  inj : Function.Injective p
  O : Set Point
  conn : IsPreconnected O
  anchor : Point
  mem : anchor ∈ O
  left : ∀ i, anchor.1 ≤ (p i).1
  clear : ∀ i, p i ∉ O
  edge : ∀ i j, G.Adj i j → Disjoint (segment ℝ (p i) (p j)) O
  block : ∀ i j, i ≠ j → ¬ G.Adj i j → (openSegment ℝ (p i) (p j) ∩ O).Nonempty

private abbrev Exterior.turn {V : Type} {G : SimpleGraph V} (D : Exterior G) (a b c : V) :=
  orient (D.p a) (D.p b) (D.p c)

private theorem Exterior.nonzero {V : Type} {G : SimpleGraph V} (D : Exterior G)
    {a b c : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) (hac : G.Adj a c) (hcb : G.Adj c b) :
    D.turn a b c ≠ 0 := by
  intro h
  obtain ⟨q, hq, hO⟩ := D.block a b hab hn
  have hq' := openSegment_subset_union (D.p a) (D.p b)
    (lineMap_of_orient_zero (D.inj.ne hab) h) hq
  rcases hq' with he | hl | hr
  · exact D.clear c (he ▸ hO)
  · exact Set.disjoint_left.mp (D.edge a c hac) (openSegment_subset_segment _ _ _ hl) hO
  · exact Set.disjoint_left.mp (D.edge c b hcb) (openSegment_subset_segment _ _ _ hr) hO

-- At a blocked point q of ab, look at the line through q and v. Below ab, an edge jk
-- cannot cross that line from the positive side if vjk is a triangle. Such a crossing
-- would put q in the closed triangle, which the exterior obstacle cannot meet.
private theorem Exterior.fan {V : Type} {G : SimpleGraph V} (D : Exterior G)
    {a b v : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) (hv : 0 < D.turn a b v) :
    ∃ f : V → ℝ, 0 < f a ∧ f b < 0 ∧ ∀ j k, G.Adj v j → G.Adj j k → G.Adj k v →
      D.turn a b j ≤ 0 → D.turn a b k ≤ 0 → 0 < f j → 0 < f k := by
  obtain ⟨q, ⟨s, t, hs, ht, hst, hp⟩, hq⟩ := D.block a b hab hn
  have hs' : s = 1 - t := by linarith
  subst s
  have hcol : orient (D.p a) (D.p b) q = 0 := by
    rw [← hp]
    unfold orient
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  let f (j : V) := orient q (D.p v) (D.p j)
  have ha : f a = t * D.turn a b v := by
    dsimp [f, turn, orient]
    rw [← hp]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hb : f b = -((1 - t) * D.turn a b v) := by
    dsimp [f, turn, orient]
    rw [← hp]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨f, ha ▸ mul_pos ht hv, hb ▸ neg_lt_zero.mpr (mul_pos hs hv), ?_⟩
  intro j k hvj hjk hkv hj hk fj
  by_contra! fk
  have hid : D.turn a b v * orient q (D.p j) (D.p k) =
      D.turn a b j * f k - D.turn a b k * f j := by
    dsimp [turn, orient, f] at *
    linear_combination ((D.p j).1 * (D.p k).2 - (D.p j).2 * (D.p k).1 +
      (D.p v).1 * ((D.p j).2 - (D.p k).2) + (D.p v).2 * ((D.p k).1 - (D.p j).1)) * hcol
  have hjk' : 0 ≤ orient q (D.p j) (D.p k) := by
    by_contra! hneg
    linarith only [hid, mul_nonneg_of_nonpos_of_nonpos hj fk,
      mul_nonpos_of_nonpos_of_nonneg hk fj.le, mul_neg_of_pos_of_neg hv hneg]
  have h₁ : 0 < orient (D.p v) (D.p j) q := (orient_cycle q _ _).symm ▸ fj
  have h₂ : 0 ≤ orient (D.p j) (D.p k) q := (orient_cycle q _ _).symm ▸ hjk'
  have h₃ : 0 ≤ orient (D.p k) (D.p v) q := by
    rw [← orient_cycle q, orient_swap q]
    exact neg_nonneg.mpr fk
  have hpos : 0 < D.turn v j k := by
    linarith only [orient_sum (D.p v) (D.p j) (D.p k) q, h₁, h₂, h₃]
  rcases triangle_exterior hpos D.conn hq D.mem (D.left v) (D.left j) (D.left k)
    (D.edge v j hvj) (D.edge j k hjk) (D.edge k v hkv) with h | h | h
  · exact h.not_ge h₂
  · exact h.not_ge h₃
  · exact h.not_ge h₁.le

private theorem turn_rev {V : Type} {G : SimpleGraph V} (D : Exterior G) (a b v : V) :
    D.turn b a v = -D.turn a b v := by unfold Exterior.turn orient; ring

-- The path a-j-k-b, with v adjacent to all its vertices. Taking j = k gives a two-edge path.
private structure FanPath {V : Type} (G : SimpleGraph V) (a b v j k : V) : Prop where
  av : G.Adj a v
  bv : G.Adj b v
  aj : G.Adj a j
  kb : G.Adj k b
  vj : G.Adj v j
  vk : G.Adj v k
  step : j = k ∨ G.Adj j k

private theorem FanPath.reverse {V : Type} {G : SimpleGraph V} {a b v j k : V}
    (P : FanPath G a b v j k) : FanPath G b a v k j :=
  ⟨P.bv, P.av, P.kb.symm, P.aj.symm, P.vk, P.vj, P.step.imp Eq.symm SimpleGraph.Adj.symm⟩

private theorem Exterior.path_side {V : Type} {G : SimpleGraph V} (D : Exterior G)
    {a b v j k : V} (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (P : FanPath G a b v j k) (hv : 0 < D.turn a b v) :
    0 < D.turn a b j ∨ 0 < D.turn a b k := by
  by_contra! h
  obtain ⟨f, ha, hb, step⟩ := D.fan hab hn hv
  have h₁ : D.turn a b a ≤ 0 := by dsimp [turn, orient]; ring_nf; rfl
  have h₂ : D.turn a b b ≤ 0 := by dsimp [turn, orient]; ring_nf; rfl
  have hj := step a j P.av.symm P.aj P.vj.symm h₁ h.1 ha
  have hk : 0 < f k := P.step.elim (fun e => e ▸ hj)
    (fun e => step j k P.vj e P.vk.symm h.1 h.2 hj)
  exact hb.not_gt (step k b P.vk P.kb P.bv h.2 h₂ hk)

private theorem Exterior.side {V : Type} {G : SimpleGraph V} (D : Exterior G)
    {a b v : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) (ha : G.Adj a v) (hb : G.Adj b v) :
    ∃ s : ℝ, 0 < s * D.turn a b v ∧ ∀ j k, FanPath G a b v j k →
      0 < s * D.turn a b j ∨ 0 < s * D.turn a b k := by
  rcases lt_or_gt_of_ne (D.nonzero hab hn ha hb.symm) with hv | hv
  · refine ⟨-1, by linarith, fun j k P => ?_⟩
    have hpos : 0 < D.turn b a v := by rw [turn_rev]; linarith
    have h := D.path_side hab.symm (fun e => hn e.symm) P.reverse hpos
    rw [turn_rev, turn_rev D a b j] at h
    simpa only [neg_one_mul] using h.symm
  · exact ⟨1, by simpa using hv, fun j k P => by simpa using D.path_side hab hn P hv⟩

private theorem between_rays (x y u v w : Point) (s : ℝ)
    (huv : 0 < orient y u v) (hvw : 0 < orient y v w) (huw : 0 < orient y u w)
    (hu : 0 < s * orient y x u) (hw : 0 < s * orient y x w) :
    0 < s * orient y x v := by
  have h : orient y u w * (s * orient y x v) =
      orient y u v * (s * orient y x w) + orient y v w * (s * orient y x u) := by
    unfold orient
    ring
  exact pos_of_mul_pos_right (h ▸ add_pos (mul_pos huv hw) (mul_pos hvw hu)) huw.le

-- Around y the rays occur in the order b, B, c, C, a. The short path through c and the
-- path through C and a force B and C onto the same side of the line through x and y.
private theorem Exterior.cap_side {V : Type} {G : SimpleGraph V} (D : Exterior G)
    {x a y b B c C : V} (hne : y ≠ x) (hn : ¬ G.Adj y x)
    (P : FanPath G y x b c c) (Q : FanPath G y x b C a)
    (hbB : 0 < D.turn y b B) (hBc : 0 < D.turn y B c) (hbc : 0 < D.turn y b c)
    (hcC : 0 < D.turn y c C) (hCa : 0 < D.turn y C a) (hca : 0 < D.turn y c a) :
    0 < D.turn x y B * D.turn x y C := by
  obtain ⟨s, hb, h⟩ := D.side hne hn P.av P.bv
  have hc := or_self_iff.mp (h c c P)
  have hB := between_rays (D.p x) _ _ _ _ s hbB hBc hbc hb hc
  have hC := (h C a Q).elim id (between_rays (D.p x) _ _ _ _ s hcC hCa hca hc)
  change 0 < s * D.turn y x B at hB
  change 0 < s * D.turn y x C at hC
  rw [turn_rev D y x B, turn_rev D y x C, neg_mul_neg]
  exact pos_of_mul_pos_right (show 0 < s ^ 2 * (D.turn y x B * D.turn y x C) by
    nlinarith only [mul_pos hB hC]) (sq_nonneg s)

private theorem support_weights (a b c u v w : Point) :
    orient b c u * orient v w a + orient c a u * orient v w b +
      orient a b u * orient v w c = orient a b c * orient v w u := by
  unfold orient
  ring

-- The supporting lines through b and c exclude each point from the triangle of the other
-- with a and A. The two resulting barycentric inequalities put a and A on the same
-- strict side of bc.
private theorem pair_separation {a A b c b₀ b₁ c₀ c₁ : Point}
    (hbb : orient b₀ b₁ b = 0) (hcc : orient c₀ c₁ c = 0)
    (ha : 0 < orient a A b) (ha' : 0 < orient a A c)
    (hb₁ : 0 < orient b₀ b₁ a) (hb₂ : 0 < orient b₀ b₁ A) (hb₃ : 0 < orient b₀ b₁ c)
    (hc₁ : 0 < orient c₀ c₁ a) (hc₂ : 0 < orient c₀ c₁ A) (hc₃ : 0 < orient c₀ c₁ b) :
    0 < orient b c a * orient b c A := by
  have h₁ := support_weights a A c b b₀ b₁
  have h₂ := support_weights a A b c c₀ c₁
  have e₁ : orient A c b = -orient b c A := by unfold orient; ring
  have e₂ : orient c a b = orient b c a := orient_cycle _ _ _ |>.trans (orient_cycle _ _ _)
  have e₃ : orient A b c = orient b c A := orient_cycle _ _ _
  have e₄ : orient b a c = -orient b c a := orient_swap _ _ _
  rw [e₁, e₂, hbb, mul_zero] at h₁
  rw [e₃, e₄, hcc, mul_zero] at h₂
  rcases lt_or_ge 0 (orient b c a) with hp | hp
  · apply mul_pos hp
    by_contra! hn
    nlinarith only [h₁, mul_nonneg (neg_nonneg.mpr hn) hb₁.le,
      mul_pos hp hb₂, mul_pos ha hb₃]
  · have hn : orient b c A < 0 := by
      by_contra! he
      nlinarith only [h₂, mul_nonneg he hc₁.le, mul_nonneg (neg_nonneg.mpr hp) hc₂.le,
        mul_pos ha' hc₃]
    apply mul_pos_of_neg_of_neg _ hn
    by_contra! he
    nlinarith only [h₁, mul_pos (neg_pos.mpr hn) hb₁, mul_nonneg he hb₂.le, mul_pos ha hb₃]

-- Each of the three opposite vertex pairs has a Boolean index. A face selects one vertex
-- from each pair, so a Boolean-valued function indexes its added vertex.
private abbrev Site := (Fin 3 × Bool) ⊕ (Fin 3 → Bool)

private abbrev core (i : Fin 3) (b : Bool) : Site := Sum.inl (i, b)

private def linked : Site → Site → Prop
  | .inl u, .inl v => u.1 ≠ v.1
  | .inl u, .inr f | .inr f, .inl u => f u.1 = u.2
  | .inr _, .inr _ => False

private instance instDecidableLinked (u v : Site) : Decidable (linked u v) := by
  cases u <;> cases v <;> simp only [linked] <;> infer_instance

private def mesh : SimpleGraph Site where
  Adj := linked
  symm := ⟨by rintro (a | f) (b | g) h <;> first | exact Ne.symm h | exact h⟩
  loopless := ⟨by rintro (a | f) <;> simp [linked]⟩

private instance instDecidableMesh : DecidableRel mesh.Adj := instDecidableLinked

-- Orient each opposite pair so that all four common neighbors lie to its left.
private theorem left_vertices (D : Exterior mesh) :
    ∃ f : Fin 3 → Bool, ∀ i j b, i ≠ j →
      0 < D.turn (core i (f i)) (core i (!(f i))) (core j b) := by
  classical
  suffices ∀ i : Fin 3, ∃ v : Bool, ∀ j b, i ≠ j →
      0 < D.turn (core i v) (core i (!v)) (core j b) by
    choose f hf using this
    exact ⟨f, hf⟩
  intro i
  obtain ⟨j, k, hij, hik, hjk⟩ := (show ∀ i : Fin 3,
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i
  have nonzero := D.nonzero (a := core i false) (b := core i true) (c := core j false)
    (by simp [core]) (by simp [mesh, linked]) hij hij.symm
  obtain ⟨v, h₀⟩ : ∃ v : Bool, 0 < D.turn (core i v) (core i (!v)) (core j false) := by
    rcases lt_or_gt_of_ne nonzero with h | h
    · exact ⟨true, by simpa only [Bool.not_true, turn_rev D (core i false), neg_pos] using h⟩
    · exact ⟨false, h⟩
  refine ⟨v, fun l e hil => ?_⟩
  have hne : core i v ≠ core i (!v) := by cases v <;> simp [core]
  have hn : ¬ mesh.Adj (core i v) (core i (!v)) := by simp [mesh, linked]
  have step (u w : Fin 3) (d f : Bool) (hiu : i ≠ u) (hiw : i ≠ w) (huw : u ≠ w)
      (hu : 0 < D.turn (core i v) (core i (!v)) (core u d)) :
      0 < D.turn (core i v) (core i (!v)) (core w f) :=
    or_self_iff.mp (D.path_side hne hn
      (show FanPath mesh _ _ (core u d) (core w f) (core w f) from
        ⟨hiu, hiu, hiw, hiw.symm, huw, huw, Or.inl rfl⟩) hu)
  by_cases hjl : j = l
  · subst l
    exact step k j false e hik hij hjk.symm (step j k false false hij hik hjk h₀)
  · exact step j l false e hij hil hjl h₀

private theorem on_pair (D : Exterior mesh) (i : Fin 3) (a b : Bool) :
    D.turn (core i a) (core i (!a)) (core i b) = 0 := by
  cases a <;> cases b <;> simp [Exterior.turn, orient] <;> ring

private theorem vary_first (D : Exterior mesh) {f : Fin 3 → Bool}
    (H : ∀ i j b, i ≠ j → 0 < D.turn (core i (f i)) (core i (!(f i))) (core j b))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (b c : Bool) :
    0 < D.turn (core i (f i)) (core j b) (core k c) *
      D.turn (core i (!(f i))) (core j b) (core k c) := by
  dsimp only [Exterior.turn]
  rw [orient_cycle (D.p (core i (f i))), orient_cycle (D.p (core i (!(f i))))]
  exact pair_separation (on_pair D j (f j) b) (on_pair D k (f k) c)
    (H i j b hij) (H i k c hki.symm)
    (H j i _ hij.symm) (H j i _ hij.symm) (H j k c hjk)
    (H k i _ hki) (H k i _ hki) (H k j b hjk.symm)

private theorem propagate_sign {p : Bool → ℝ} {f : Bool} (h : 0 < p f * p (!f))
    (hi : 0 < p f) (b : Bool) : 0 < p b := by
  have ho := pos_of_mul_pos_right h hi.le
  cases f <;> cases b <;> assumption

private theorem rotate_turn {V : Type} {G : SimpleGraph V} {D : Exterior G} {a b c : V}
    (h : 0 < D.turn a b c) : 0 < D.turn b c a := by
  change 0 < orient _ _ _ at *
  rwa [← orient_cycle (D.p a)]

private theorem mixed_turns (D : Exterior mesh) {f : Fin 3 → Bool}
    (H : ∀ i j b, i ≠ j → 0 < D.turn (core i (f i)) (core i (!(f i))) (core j b))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (h : 0 < D.turn (core i (f i)) (core j (f j)) (core k (f k))) :
    ∀ a b c, 0 < D.turn (core i a) (core j b) (core k c) := by
  intro a b c
  have ha := propagate_sign (p := fun x => D.turn (core i x) (core j (f j)) (core k (f k)))
    (vary_first D H hij hjk hki _ _) h a
  have hb := propagate_sign (p := fun x => D.turn (core j x) (core k (f k)) (core i a))
    (vary_first D H hjk hki hij _ _) (rotate_turn ha) b
  have hc := propagate_sign (p := fun x => D.turn (core k x) (core i a) (core j b))
    (vary_first D H hki hij hjk _ _) (rotate_turn hb) c
  exact rotate_turn hc

private theorem cap_constraint (D : Exterior mesh) {f : Fin 3 → Bool}
    (H : ∀ i j b, i ≠ j → 0 < D.turn (core i (f i)) (core i (!(f i))) (core j b))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (h : 0 < D.turn (core i (f i)) (core j (f j)) (core k (f k))) :
    0 < D.turn (.inr f) (core i (!(f i))) (core j (!(f j))) *
      D.turn (.inr f) (core i (!(f i))) (core k (!(f k))) := by
  let x : Site := .inr f
  let a := core i (f i)
  let y := core i (!(f i))
  let b := core j (f j)
  let B := core j (!(f j))
  let c := core k (f k)
  let C := core k (!(f k))
  have P : FanPath mesh y x b c c :=
    ⟨hij, rfl, hki.symm, rfl, hjk, hjk, Or.inl rfl⟩
  have Q : FanPath mesh y x b C a :=
    ⟨hij, rfl, hki.symm, rfl, hjk, hij.symm, Or.inr hki⟩
  have hm := mixed_turns D H hij hjk hki h
  apply D.cap_side (by simp [x, y, core]) (by simp [mesh, linked, x, y, core]) P Q
  · exact rotate_turn (rotate_turn (H j i (!(f i)) hij.symm))
  · exact hm _ _ _
  · exact hm _ _ _
  · exact rotate_turn (rotate_turn (H k i (!(f i)) hki))
  · exact rotate_turn (H i k (!(f k)) hki.symm)
  · exact rotate_turn (H i k (f k) hki.symm)

-- At the three unselected endpoints the same-side constraints would make three
-- consecutive pairs of oriented areas have negative products, including the last and first.
private theorem no_exterior (D : Exterior mesh) : False := by
  obtain ⟨f, H⟩ := left_vertices D
  have bad {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
      (h : 0 < D.turn (core i (f i)) (core j (f j)) (core k (f k))) : False := by
    let d (l m : Fin 3) := D.turn (.inr f) (core l (!(f l))) (core m (!(f m)))
    have hij' : 0 < d i j * d i k := cap_constraint D H hij hjk hki h
    have hjk' : 0 < d j k * d j i := cap_constraint D H hjk hki hij (rotate_turn h)
    have hki' : 0 < d k i * d k j := cap_constraint D H hki hij hjk (rotate_turn (rotate_turn h))
    have neg (l m : Fin 3) : d l m = -d m l := orient_swap _ _ _
    rw [neg i k] at hij'
    rw [neg j i] at hjk'
    rw [neg k j] at hki'
    nlinarith only [mul_pos (mul_pos hij' hjk') hki', sq_nonneg (d i j * d j k * d k i)]
  have hp := vary_first D H (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) (f 1) (f 2)
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hp)) with hn | hn
  · apply bad (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
    change 0 < orient _ _ _
    rw [orient_swap]
    exact neg_pos.mpr hn
  · exact bad (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hn

private abbrev Board := Bool × Site

private abbrev joined (u v : Board) : Prop := u.1 = v.1 ∧ linked u.2 v.2

private instance instDecidableJoined (u v : Board) : Decidable (joined u v) := by
  unfold joined
  infer_instance

private noncomputable def label := Fintype.equivFin Board

private noncomputable def witness : SimpleGraph (Fin (Fintype.card Board)) where
  Adj u v := joined (label.symm u) (label.symm v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, (show mesh.Adj _ _ from h.2).symm⟩⟩
  loopless := ⟨fun u h => mesh.loopless.irrefl (label.symm u).2 h.2⟩

private theorem witness_adj (u v : Board) : witness.Adj (label u) (label v) ↔ joined u v := by
  change joined (label.symm (label u)) (label.symm (label v)) ↔ _
  simp

private abbrev GridPoint := ℤ × ℤ

-- The false vertices form the outer triangle. The remaining seven bounded faces each
-- contain their added vertex, and the eighth added vertex lies beyond the outer triangle.
private def position : Site → GridPoint
  | .inl (i, b) =>
    match i.val, b with
    | 0, false => (1, 1)
    | 0, true => (398, 392)
    | 1, false => (907, 9)
    | 1, true => (99, 392)
    | _, false => (3, 900)
    | _, true => (390, 99)
  | .inr f =>
    match f 0, f 1, f 2 with
    | false, false, false => (-300, -291)
    | true, false, false => (433, 436)
    | false, true, false => (39, 436)
    | true, true, false => (167, 562)
    | false, false, true => (438, 30)
    | true, false, true => (561, 166)
    | false, true, true => (168, 160)
    | true, true, true => (297, 291)

private def layout (u : Board) : GridPoint :=
  let p := position u.2
  if u.1 then (p.1 + 2048, p.2 + 127) else p

private def gridTurn (a b c : GridPoint) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def separates (a b c d : GridPoint) : Prop :=
  (0 < gridTurn a b c ∧ 0 < gridTurn a b d) ∨
  (gridTurn a b c < 0 ∧ gridTurn a b d < 0) ∨
  ((c = a ∨ c = b) ∧ gridTurn a b d ≠ 0) ∨ ((d = a ∨ d = b) ∧ gridTurn a b c ≠ 0)

private instance instDecidableSeparates (a b c d : GridPoint) : Decidable (separates a b c d) := by
  unfold separates
  infer_instance

private def point (a : GridPoint) : Point := (a.1, a.2)

private theorem gridTurn_cast (a b c : GridPoint) :
    (gridTurn a b c : ℝ) = orient (point a) (point b) (point c) := by
  simp [gridTurn, orient, point]

private def mix (a b : Point) (t : ℝ) : Point :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

private theorem param {q a b : Point} (h : q ∈ SimpleGraph.Segment a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = mix a b t := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  exact ⟨t, ht, ht', Prod.ext hx hy⟩

private theorem mix_turn (a b c d : Point) (t : ℝ) :
    orient a b (mix c d t) = (1 - t) * orient a b c + t * orient a b d := by
  unfold orient mix
  ring

private theorem separates_sound {a b c d : GridPoint} {q : Point} (h : separates a b c d)
    (hs : q ∈ SimpleGraph.Segment (point a) (point b))
    (ht : q ∈ SimpleGraph.Segment (point c) (point d)) :
    q ∈ ({point a, point b} : Set Point) ∩ {point c, point d} := by
  obtain ⟨u, _, _, hu⟩ := param hs
  obtain ⟨t, ht₀, ht₁, hq⟩ := param ht
  have hz : orient (point a) (point b) q = 0 := by rw [hu]; unfold mix orient; ring
  rw [hq, mix_turn, ← gridTurn_cast, ← gridTurn_cast] at hz
  have strict (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < (1 - t) * x + t * y := by
    rcases ht₀.eq_or_lt with he | he
    · simp [← he, hx]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx.le) (mul_pos he hy)
  rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hd, hc⟩
  · exact False.elim ((strict _ _ (by exact_mod_cast hc) (by exact_mod_cast hd)).ne' hz)
  · have hn := strict (-((gridTurn a b c : ℤ) : ℝ)) (-((gridTurn a b d : ℤ) : ℝ))
      (neg_pos.mpr (by exact_mod_cast hc)) (neg_pos.mpr (by exact_mod_cast hd))
    linarith
  · have hc₀ : gridTurn a b c = 0 := by rcases hc with rfl | rfl <;> simp [gridTurn, mul_comm]
    simp only [hc₀, Int.cast_zero, mul_zero, zero_add, mul_eq_zero, Int.cast_eq_zero] at hz
    rw [hq, hz.resolve_right hd]
    simpa [mix] using hc.imp (congrArg point) (congrArg point)
  · have hd₀ : gridTurn a b d = 0 := by rcases hd with rfl | rfl <;> simp [gridTurn, mul_comm]
    simp only [hd₀, Int.cast_zero, mul_zero, add_zero, mul_eq_zero, Int.cast_eq_zero] at hz
    rw [hq, ← sub_eq_zero.mp (hz.resolve_right hc)]
    simpa [mix] using hd.imp (congrArg point) (congrArg point)

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the integer separation predicates for all pairs of edges of the drawing.
private theorem layout_edges : ∀ u v : Board, joined u v → ∀ w z : Board, joined w z →
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) ∨
      separates (layout u) (layout v) (layout w) (layout z) ∨
      separates (layout w) (layout z) (layout u) (layout v) := by
  decide +kernel

private theorem layout_injective : Function.Injective layout := by
  change ∀ u v : Board, layout u = layout v → u = v
  decide +kernel

private theorem witness_planar : witness.IsPlanar := by
  let p (i : Fin (Fintype.card Board)) := point (layout (label.symm i))
  have inj : Function.Injective p := by
    intro u v h
    apply label.symm.injective
    apply layout_injective
    apply Prod.ext
    · have hx := congrArg Prod.fst h
      dsimp [p, point] at hx
      exact_mod_cast hx
    · have hy := congrArg Prod.snd h
      dsimp [p, point] at hy
      exact_mod_cast hy
  refine Or.inr ⟨p, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro u v w z huv hwz hdiff q hq
  rcases layout_edges _ _ huv _ _ hwz with ⟨h, h'⟩ | ⟨h, h'⟩ | h | h
  · exact (hdiff (by rw [label.symm.injective h, label.symm.injective h'])).elim
  · exact (hdiff (by rw [label.symm.injective h, label.symm.injective h', Set.pair_comm])).elim
  · exact separates_sound h hq.1 hq.2
  · exact And.symm (separates_sound h hq.2 hq.1)

private theorem witness_lower (h : ℕ) (hh : h ≤ 1) : ¬ HasObstacleRepresentation witness h := by
  classical
  rintro ⟨p, O, hp, hconn, hclear, hedge, hblock⟩
  let idx (b : Bool) (v : Site) := label (b, v)
  let loc (b : Bool) (v : Site) := p (idx b v)
  have least (b : Bool) : ∃ u, ∀ v, (loc b u).1 ≤ (loc b v).1 := by
    obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (fun v => (loc b v).1)
      (Finset.univ_nonempty : (Finset.univ : Finset Site).Nonempty)
    exact ⟨u, fun v => hu v (Finset.mem_univ v)⟩
  obtain ⟨u, hu⟩ := least false
  obtain ⟨v, hv⟩ := least true
  have hdiff : idx false u ≠ idx true v := label.injective.ne (by simp)
  have hn : ¬ witness.Adj (idx false u) (idx true v) := by simp [idx, witness_adj, joined]
  obtain ⟨k, r, hr, hrO⟩ := hblock _ _ hdiff hn
  have hmax : r.1 ≤ max (loc false u).1 (loc true v).1 := by
    obtain ⟨s, t, hs, ht, hst, he⟩ := hr
    have hx := congrArg Prod.fst he
    change s * (loc false u).1 + t * (loc true v).1 = r.1 at hx
    calc
      r.1 = s * (loc false u).1 + t * (loc true v).1 := hx.symm
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      _ = _ := by rw [← add_mul, hst, one_mul]
  obtain ⟨b, left⟩ : ∃ b, ∀ w, r.1 ≤ (loc b w).1 := by
    rcases le_total (loc false u).1 (loc true v).1 with he | he
    · rw [max_eq_right he] at hmax
      exact ⟨true, fun w => hmax.trans (hv w)⟩
    · rw [max_eq_left he] at hmax
      exact ⟨false, fun w => hmax.trans (hu w)⟩
  have hi : Function.Injective (idx b) := fun _ _ e => congrArg Prod.snd (label.injective e)
  have hadj (i j : Site) : witness.Adj (idx b i) (idx b j) ↔ mesh.Adj i j := by
    rw [witness_adj]
    exact and_iff_right rfl
  apply no_exterior
  refine ⟨loc b, hp.comp hi, O k, (hconn k).isPreconnected, r, hrO, left,
    fun i => hclear k _, fun i j e => hedge _ _ ((hadj i j).mpr e) k, ?_⟩
  intro i j hij hn
  obtain ⟨l, z, hz, hO⟩ := hblock _ _ (hi.ne hij) (hn ∘ (hadj i j).mp)
  obtain rfl : l = k := Fin.ext (by have := l.isLt; have := k.isLt; omega)
  exact ⟨z, mem_openSegment_of_ne_left_right (fun e => hclear _ _ (e ▸ hO))
    (fun e => hclear _ _ (e ▸ hO)) hz, hO⟩

/--
Resolved true: Berman, Chappell, Faudree, Gimbel, Hartman and Williams proved, with a
computer-assisted lower bound, that the icosahedron, a planar graph, has obstacle number `2` with
arbitrary connected obstacles. Source: Open Problem Garden, Obstacle number of planar graphs (node
37357; H. Alpert, C. Koch and J. D. Laison),
http://www.openproblemgarden.org/op/obstacle_number_of_planar_graphs; resolution: L. W. Berman, G.
G. Chappell, J. R. Faudree, J. Gimbel, C. Hartman and G. I. Williams, Graphs with obstacle number
greater than one, J. Graph Algorithms Appl. 21(6) (2017), 1107-1119, doi:10.7155/jgaa.00452;
arXiv:1606.03782, Proposition 5.3(2): obs(I) = 2 for the icosahedron I (lower bound
computer-assisted via a SAT instance, Section 5); abstract: this answers 'a question of Alpert,
Koch, & Laison asking whether all planar graphs have obstacle number at most 1'; Section 1 defines
obstacle representations with connected obstacles, https://doi.org/10.7155/jgaa.00452.
-/
public theorem planarGraphObstacleNumberAboveOne_holds : planarGraphObstacleNumberAboveOne := by
  exact ⟨_, witness, witness_planar, witness_lower⟩

end MathlibExt.GraphTheory.PlanarObstacleNumberTwoOpenGardenProblem37357Wanted
