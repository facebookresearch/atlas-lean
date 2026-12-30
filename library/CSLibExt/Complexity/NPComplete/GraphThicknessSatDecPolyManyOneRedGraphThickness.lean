/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
import CSLibExt.Complexity.NPComplete.CubicChromaticIndexHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.CloseTriangle
import MathlibExt.GraphTheory.HamiltonianBook.Drawing

/-!
# SAT reduces to GRAPH THICKNESS

This module defines GRAPH THICKNESS as a decision problem over bit strings
(`MetaMathlibExt.Complexity.NPComplete.GraphThickness.graphThicknessDec`) and proves
`MetaMathlibExt.Complexity.NPComplete.GraphThickness.satDec_polyManyOneRed_graphThickness`:
SAT has a polynomial-time many-one reduction to it, which preserves the decision on every bit
string.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.GraphThickness.satDec_polyManyOneRed_graphThickness`.

## Proof

We compose the proved reduction from SAT to edge 3-colourability of cubic graphs
`MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex.satDec_polyManyOneRed_cubicChromaticIndex`
with a reduction from it to GRAPH THICKNESS with bound `3`, following the approach of
arXiv:2602.07607 (Lee, Liu and Tsai) for fixed thickness three.

* **The core.** A fixed graph on `40` vertices is the union of three edge-disjoint
  triangulations, each with `3 · 40 - 6` edges and an explicit two-page book embedding (checked by
  `decide`), and the vertices `21, …, 39` form an independent set of `19` label vertices.
* **The instance.** For a cubic graph with edge list `E`, each edge gets a label below `19` by a
  greedy rule, so that two edges get different labels when an endpoint of one equals or is
  adjacent to an endpoint of the other. The output graph is the core, the cubic graph shifted past
  the core, and for each edge `e = uv` the two edges joining `u` and `v` to the label vertex of
  `e`; the bound is `3`. Bit strings that encode no instance, instances with `2|E| ≠ 3n`, and
  instances where the greedy rule runs out of labels go to an instance with bound `0`.
* **Completeness.** For a proper 3-edge-colouring, layer `c` is the `c`-th core triangulation
  together with the triangle on `u`, `v` and the label vertex of every edge `uv` of colour `c`.
  Pendant triangles keep a two-page book embedding, hence a straight-line planar drawing.
* **Soundness.** By the planar edge bound, every planar layer has exactly `3 · 40 - 6` edges
  inside the core. In a saturated general-position drawing, two core vertices that each lie on a
  line with the whole core on one side are then adjacent, and a walk outside the core that leaves
  a core vertex between two consecutive neighbours stays inside their empty triangle. So in one
  layer two label vertices are never joined through vertices outside the core. Hence the label
  edges at a vertex of the cubic graph lie in different layers, so every vertex has degree at most
  three and, with `2|E| = 3n`, the graph is cubic; the label edges at both ends of an edge lie in
  the layer of the edge; and the layers of the edges form a proper 3-edge-colouring.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN3] GRAPH
GENUS (comment: "Does `G` have thickness `K` or less" is listed as an open
generalization of planarity);
A. Mansfield, "Determining the thickness of graphs is NP-hard", Mathematical
Proceedings of the Cambridge Philosophical Society 93 (1983), 9-23,
doi:10.1017/S030500410006028X.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphThickness

open Classical in
/-- GRAPH THICKNESS as a decision problem over bitstrings. -/
noncomputable def graphThicknessDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphThicknessInstance) x with
  | some i => decide (WellFormed i ∧ GraphThicknessFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GraphThickness

end

namespace MetaMathlibExt.Complexity.NPComplete.GraphThickness

section Hull

open SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

/-- The drawing of `T` on the original labels extends to a saturated drawing of a graph on the
labels with the frame. -/
private theorem gh_complete {α : Type} [Finite α] {T : SimpleGraph α}
    {P : WithFrame α → Point} (hgen : General P) (hsat : Saturated (P ∘ Sum.inl) T) :
    ∃ G : SimpleGraph (WithFrame α),
      (∀ u v, T.Adj u v → G.Adj (.inl u) (.inl v)) ∧ Saturated P G := by
  have hsep := hsat.clear.separate hsat.inj
  have hs : Separate P (T.map Function.Embedding.inl) := by
    intro x y z w hxy hzw xz xw yz yw q hq hq'
    rw [map_adj] at hxy hzw
    obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
    obtain ⟨u', v', huv', rfl, rfl⟩ := hzw
    exact hsep huv huv' (fun e => xz (congrArg _ e)) (fun e => xw (congrArg _ e))
      (fun e => yz (congrArg _ e)) (fun e => yw (congrArg _ e)) hq hq'
  obtain ⟨G, hle, hG⟩ := hs.complete hgen
  exact ⟨G, fun u v h => hle ((map_adj _ _ _ _).mpr ⟨u, v, h, rfl, rfl⟩), hG⟩

/-- The planar edge bound leaves room for at most six edges between the frame and the original
labels. -/
private theorem gh_six {α : Type} [Fintype α] {T : SimpleGraph α}
    {P : WithFrame α → Point} {G : SimpleGraph (WithFrame α)} [DecidableRel G.Adj]
    (hfr : Framed P) (hG : Saturated P G) (hTG : ∀ u v, T.Adj u v → G.Adj (.inl u) (.inl v))
    (hcard : 3 ≤ Fintype.card α) (hcount : 3 * Fintype.card α - 6 ≤ T.edgeSet.ncard) :
    ∑ i, (Finset.univ.filter fun u => G.Adj (.inr i) (.inl u)).card ≤ 6 := by
  classical
  have hpl : G.IsPlanar := Or.inr ⟨P, hG.inj, fun _ _ h => hG.inj.ne h.ne, hG.clear⟩
  have hn : Fintype.card (WithFrame α) = Fintype.card α + 3 := by simp [WithFrame]
  have hb := (IsPlanar.degree_sum_bounds G hpl (by omega)).1
  rw [hn] at hb
  have hdeg (x : WithFrame α) : G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [hdeg, Fintype.sum_sum_type, Finset.sum_add_distrib] at hb
  have h1 : 2 * (3 * Fintype.card α - 6) ≤
      ∑ u, ∑ v, (if G.Adj (.inl u) (.inl v) then 1 else 0 : ℕ) := by
    have e1 : T.edgeSet.ncard = T.edgeFinset.card := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    calc 2 * (3 * Fintype.card α - 6) ≤ 2 * T.edgeFinset.card := by omega
      _ = ∑ u, T.degree u := T.sum_degrees_eq_twice_card_edges.symm
      _ ≤ _ := Finset.sum_le_sum fun u _ => by
        rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
        exact Finset.card_le_card fun v hv => by simpa using hTG u v (by simpa using hv)
  have h2 : ∑ u, ∑ j, (if G.Adj (.inl u) (.inr j) then 1 else 0 : ℕ) =
      ∑ i, (Finset.univ.filter fun u => G.Adj (.inr i) (.inl u)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun u _ => if_congr (G.adj_comm _ _) rfl rfl
  have h3 : ∑ i, ∑ v, (if G.Adj (.inr i) (.inl v) then 1 else 0 : ℕ) =
      ∑ i, (Finset.univ.filter fun u => G.Adj (.inr i) (.inl u)).card := by
    simp only [Finset.card_filter]
  have h4 : ∑ i : Fin 3, ∑ j : Fin 3, (if G.Adj (.inr i) (.inr j) then 1 else 0 : ℕ) = 6 := by
    have hc (i j : Fin 3) : G.Adj (.inr i) (.inr j) ↔ i ≠ j :=
      ⟨fun h e => h.ne (congrArg _ e), hfr.adjacent hG⟩
    simp only [hc]
    decide
  omega

/-- A vertex with a closed half-plane containing every original vertex is adjacent to a
corner. -/
private theorem gh_corner {α : Type} [Finite α] {P : WithFrame α → Point}
    {G : SimpleGraph (WithFrame α)} (hfr : Framed P) (hG : Saturated P G) {a : α}
    (ha : ∃ d : Point, d ≠ 0 ∧ ∀ u, ¬ 0 < det2 d (P (.inl u) - P (.inl a))) :
    ∃ i, G.Adj (.inr i) (.inl a) := by
  obtain ⟨d, hd, hu⟩ := ha
  obtain ⟨w, hw, hpos⟩ := hfr.surround hG a d hd
  rcases w with u | i
  · exact absurd hpos (hu u)
  · exact ⟨i, hw.symm⟩

/-- The sector on the left of a frame edge ends at an original vertex. -/
private theorem gh_t {α : Type} [Finite α] {P : WithFrame α → Point}
    {G : SimpleGraph (WithFrame α)} (hfr : Framed P) (hG : Saturated P G) (v : α) (i : Fin 3) :
    ∃ t : α, Sector P G (.inr i) (.inr (i + 1)) (.inl t) := by
  obtain ⟨⟨b, hb, -⟩, -⟩ := hfr.boundary hG i
  rcases b with t | j
  · exact ⟨t, hb⟩
  exfalso
  have h1 : j ≠ i := by
    rintro rfl
    exact hb.snd.ne rfl
  have h2 : j ≠ i + 1 := by
    rintro rfl
    have hp := hb.pos
    simp [turn, mul_comm] at hp
  have h3 : j = i + 2 := by
    revert h1 h2
    fin_cases i <;> fin_cases j <;> decide
  subst h3
  have e1 : i + 2 + 1 = i := by fin_cases i <;> rfl
  have e2 : i + 2 = i + 1 + 1 := by fin_cases i <;> rfl
  refine hb.empty hG (x := .inl v) (hfr.left_side rfl _ Sum.inr_ne_inl Sum.inr_ne_inl) ?_
    (hfr.left_side e2 _ Sum.inr_ne_inl Sum.inr_ne_inl)
  rw [← turn_rot]
  exact hfr.left_side e1.symm _ Sum.inr_ne_inl Sum.inr_ne_inl

/-- A cyclic sign pattern on three nonzero values with both signs has a positive value followed
by a negative one. -/
private theorem gh_sign (σ : Fin 3 → ℝ) (h0 : ∀ k, σ k ≠ 0) (hn : ∃ i, σ i < 0)
    (hp : ∃ j, 0 < σ j) : ∃ k, 0 < σ k ∧ σ (k + 1) < 0 := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hp
  by_contra! h
  have step (k : Fin 3) (hk : 0 < σ k) : 0 < σ (k + 1) := (h k hk).lt_of_ne (h0 _).symm
  have h1 := step _ hj
  have h2 := step _ h1
  fin_cases i <;> fin_cases j <;> simp at hi hj h1 h2 <;> linarith

/-- When another original vertex `v ≠ t` exists, `t` cannot lie at the end of all three frame
sectors, since `v` would lie strictly inside one of the three triangles. -/
private theorem gh_not_all {α : Type} [Finite α] {P : WithFrame α → Point}
    {G : SimpleGraph (WithFrame α)} (hfr : Framed P) (hG : Saturated P G) {t v : α}
    (hv : v ≠ t) (hs : ∀ k : Fin 3, Sector P G (.inr k) (.inr (k + 1)) (.inl t)) : False := by
  have hne : P (.inl v) - P (.inl t) ≠ 0 :=
    sub_ne_zero.mpr (hG.inj.ne fun e => hv (Sum.inl.inj e))
  have h0 (k : Fin 3) : turn (P (.inl t)) (P (.inr k)) (P (.inl v)) ≠ 0 :=
    hG.pos Sum.inl_ne_inr (fun e => hv (Sum.inl.inj e).symm) Sum.inr_ne_inl
  obtain ⟨i, hi⟩ := hfr.corner_left t _ hne
  obtain ⟨j, hj⟩ := hfr.corner_left t _ (neg_ne_zero.mpr hne)
  have hj' : 0 < turn (P (.inl t)) (P (.inr j)) (P (.inl v)) := by
    simp only [turn, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at hj ⊢
    linarith
  obtain ⟨k, hk, hk'⟩ := gh_sign (fun k => turn (P (.inl t)) (P (.inr k)) (P (.inl v))) h0
    ⟨i, by
      rw [turn_swap]
      exact neg_lt_zero.mpr hi⟩ ⟨j, hj'⟩
  have f := ((hs k).rotate hG).rotate hG
  refine f.empty hG (x := .inl v) hk ?_ (hfr.left_side rfl _ Sum.inr_ne_inl Sum.inr_ne_inl)
  rw [turn_swap]
  exact neg_pos.mpr hk'

/-- If two original vertices are not adjacent, the vertices farthest from the line through
them on either side give two more vertices with supporting half-planes. -/
private theorem gh_extreme {α : Type} [Finite α] {T : SimpleGraph α} {p : α → Point}
    (hsat : Saturated p T) {a b : α} (hab : a ≠ b) (hn : ¬ T.Adj a b) :
    ∃ c d : α, (∃ e : Point, e ≠ 0 ∧ ∀ u, ¬ 0 < det2 e (p u - p c)) ∧
      (∃ e : Point, e ≠ 0 ∧ ∀ u, ¬ 0 < det2 e (p u - p d)) ∧
      a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  have := Fintype.ofFinite α
  obtain ⟨x, y, -, ax, ay, bx, by', t, ht, hz⟩ := hsat.block hab hn
  have hx : turn (p a) (p b) (p x) ≠ 0 := hsat.pos hab ax bx
  have hy : turn (p a) (p b) (p y) ≠ 0 := hsat.pos hab ay by'
  have hz0 : turn (p a) (p b) (mix (p a) (p b) t) = 0 :=
    turn_zero (segment_iff.mpr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  have sw (q : Point) : turn (p b) (p a) q = -turn (p a) (p b) q := by
    simp only [turn]
    ring
  have hpos : ∃ u, 0 < turn (p a) (p b) (p u) := by
    by_contra! hneg
    have hx' := (hneg x).lt_of_ne hx
    have hy' := (hneg y).lt_of_ne hy
    have := side hz (a := p b) (b := p a) (by rw [sw]; linarith) (by rw [sw]; linarith)
    rw [sw] at this
    linarith
  have hneg : ∃ u, turn (p a) (p b) (p u) < 0 := by
    by_contra! hpos'
    have := side hz ((hpos' x).lt_of_ne' hx) ((hpos' y).lt_of_ne' hy)
    linarith
  obtain ⟨u₁, hu₁⟩ := hpos
  obtain ⟨u₂, hu₂⟩ := hneg
  obtain ⟨c, -, hc⟩ := Finset.univ.exists_max_image (fun u => turn (p a) (p b) (p u))
    ⟨a, Finset.mem_univ _⟩
  obtain ⟨d, -, hd⟩ := Finset.univ.exists_min_image (fun u => turn (p a) (p b) (p u))
    ⟨a, Finset.mem_univ _⟩
  have hcpos : 0 < turn (p a) (p b) (p c) := hu₁.trans_le (hc u₁ (Finset.mem_univ _))
  have hdneg : turn (p a) (p b) (p d) < 0 := (hd u₂ (Finset.mem_univ _)).trans_lt hu₂
  have ha0 : turn (p a) (p b) (p a) = 0 := by simp [turn]
  have hb0 : turn (p a) (p b) (p b) = 0 := by simp [turn, mul_comm]
  have hba : p b - p a ≠ 0 := sub_ne_zero.mpr (hsat.inj.ne hab.symm)
  refine ⟨c, d, ⟨p b - p a, hba, fun u hu => ?_⟩,
    ⟨p a - p b, sub_ne_zero.mpr (hsat.inj.ne hab), fun u hu => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have e : det2 (p b - p a) (p u - p c) =
        turn (p a) (p b) (p u) - turn (p a) (p b) (p c) := by
      simp only [turn, det2, Prod.fst_sub, Prod.snd_sub]
      ring
    linarith [hc u (Finset.mem_univ _)]
  · have e : det2 (p a - p b) (p u - p d) =
        turn (p a) (p b) (p d) - turn (p a) (p b) (p u) := by
      simp only [turn, det2, Prod.fst_sub, Prod.snd_sub]
      ring
    linarith [hd u (Finset.mem_univ _)]
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rintro rfl
    linarith

/-- Counting incidences between three sets: four distinct elements in the union and three
elements shared by consecutive sets, not all equal, give at least seven incidences. -/
private theorem gh_seven {β : Type} [DecidableEq β] (S : Fin 3 → Finset β) (t : Fin 3 → β)
    (ht : ∀ i, t i ∈ S i ∧ t i ∈ S (i + 1)) (hne : ¬ (t 0 = t 1 ∧ t 1 = t 2))
    {y₁ y₂ y₃ y₄ : β} (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h14 : y₁ ≠ y₄) (h23 : y₂ ≠ y₃)
    (h24 : y₂ ≠ y₄) (h34 : y₃ ≠ y₄) (hy : ∀ y ∈ ({y₁, y₂, y₃, y₄} : Finset β), ∃ i, y ∈ S i) :
    7 ≤ ∑ i, (S i).card := by
  rw [Fin.sum_univ_three]
  have u1 := Finset.card_union_add_card_inter (S 0) (S 1)
  have u2 := Finset.card_union_add_card_inter (S 0 ∪ S 1) (S 2)
  have hU : 4 ≤ (S 0 ∪ S 1 ∪ S 2).card := by
    have h4 : ({y₁, y₂, y₃, y₄} : Finset β).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    rw [← h4]
    refine Finset.card_le_card fun y hy' => ?_
    obtain ⟨i, hi⟩ := hy y hy'
    fin_cases i <;> simp_all
  obtain ⟨t00, t01⟩ := ht 0
  obtain ⟨t11, t12⟩ := ht 1
  obtain ⟨t22, t20⟩ := ht 2
  change t 2 ∈ S 0 at t20
  change t 1 ∈ S 2 at t12
  by_cases e12 : t 1 = t 2
  · have e01 : t 0 ≠ t 1 := fun e => hne ⟨e, e12⟩
    have k1 : 2 ≤ (S 0 ∩ S 1).card := by
      refine (Finset.card_pair e01).symm.le.trans (Finset.card_le_card fun z hz => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨t00, t01⟩
      · exact Finset.mem_inter.mpr ⟨e12 ▸ t20, t11⟩
    have k2 : 1 ≤ ((S 0 ∪ S 1) ∩ S 2).card :=
      Finset.card_pos.mpr ⟨t 2, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ t20, t22⟩⟩
    omega
  · have k1 : 2 ≤ ((S 0 ∪ S 1) ∩ S 2).card := by
      refine (Finset.card_pair e12).symm.le.trans (Finset.card_le_card fun z hz => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ t11, t12⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ t20, t22⟩
    have k2 : 1 ≤ (S 0 ∩ S 1).card :=
      Finset.card_pos.mpr ⟨t 0, Finset.mem_inter.mpr ⟨t00, t01⟩⟩
    omega

/-- **Lemma HULL.** Let `T` be a finite graph on `n := Fintype.card α ≥ 3` vertices with a
saturated general-position drawing inside the standard triangle (whose corners are the three
extra labels) and at least `3n - 6` edges. Two distinct vertices each having a closed half-plane
through it containing all vertices are adjacent. -/
private theorem lemmaHull {α : Type} [Fintype α] {T : SimpleGraph α}
    {P : WithFrame α → Point} (hfr : Framed P) (hgen : General P)
    (hsat : Saturated (P ∘ Sum.inl) T) (hcard : 3 ≤ Fintype.card α)
    (hcount : 3 * Fintype.card α - 6 ≤ T.edgeSet.ncard) {a b : α} (hab : a ≠ b)
    (ha : ∃ d : Point, d ≠ 0 ∧ ∀ u, ¬ 0 < det2 d (P (.inl u) - P (.inl a)))
    (hb : ∃ d : Point, d ≠ 0 ∧ ∀ u, ¬ 0 < det2 d (P (.inl u) - P (.inl b))) : T.Adj a b := by
  classical
  by_contra hnab
  obtain ⟨G, hTG, hG⟩ := gh_complete hgen hsat
  choose t ht using gh_t hfr hG a
  have hf := gh_six hfr hG hTG hcard hcount
  obtain ⟨c, d, hc, hd, hac, hbc, had, hbd, hcd⟩ := gh_extreme hsat hab hnab
  have hall : ¬ (t 0 = t 1 ∧ t 1 = t 2) := by
    rintro ⟨h01, h12⟩
    have hs (k : Fin 3) : Sector P G (.inr k) (.inr (k + 1)) (.inl (t 0)) := by
      fin_cases k
      · exact ht 0
      · rw [h01]
        exact ht 1
      · rw [h01, h12]
        exact ht 2
    by_cases hat : a = t 0
    · exact gh_not_all hfr hG (v := b) (fun e => hab (hat.trans e.symm)) hs
    · exact gh_not_all hfr hG hat hs
  have hmem (y : α) (hy : ∃ e : Point, e ≠ 0 ∧ ∀ u, ¬ 0 < det2 e (P (.inl u) - P (.inl y))) :
      ∃ i, y ∈ Finset.univ.filter fun u => G.Adj (.inr i) (.inl u) := by
    obtain ⟨i, hi⟩ := gh_corner hfr hG hy
    exact ⟨i, by simpa using hi⟩
  have h7 : 7 ≤ ∑ i, (Finset.univ.filter fun u => G.Adj (.inr i) (.inl u)).card :=
    gh_seven (fun i => Finset.univ.filter fun u => G.Adj (.inr i) (.inl u)) t
      (fun i => ⟨by simpa using (ht i).snd, by simpa using ((ht i).rotate hG).fst⟩) hall
      hab hac had hbc hbd hcd (by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        exacts [hmem _ ha, hmem _ hb, hmem _ hc, hmem _ hd])
  exact absurd (h7.trans hf) (by norm_num)

end Hull

section LemmaX

open SimpleGraph SimpleGraph.PlanarGrid


open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm)

/-- A point on the line `A C` with nonnegative turns from the other two sides of a positively
oriented triangle `A C D` lies on the closed side `[A, C]`. -/
private theorem gx_side {A C D z : Point} (hS : 0 < turn A C D) (h0 : turn A C z = 0)
    (h1 : 0 ≤ turn C D z) (h2 : 0 ≤ turn D A z) : z ∈ Segment A C := by
  have k1 : turn A C D * z.1 = turn C D z * A.1 + turn D A z * C.1 + turn A C z * D.1 := by
    simp only [turn]; ring
  have k2 : turn A C D * z.2 = turn C D z * A.2 + turn D A z * C.2 + turn A C z * D.2 := by
    simp only [turn]; ring
  have k3 : turn C D z + turn D A z + turn A C z = turn A C D := by simp only [turn]; ring
  refine ⟨turn D A z / turn A C D, div_nonneg h2 hS.le, (div_le_one hS).mpr (by linarith),
    ?_, ?_⟩
  · field_simp
    linear_combination k1 + A.1 * k3 + (D.1 - A.1) * h0
  · field_simp
    linear_combination k2 + A.2 * k3 + (D.2 - A.2) * h0

/-- A segment from a point strictly inside a positively oriented triangle to a point not strictly
inside it meets a closed side. -/
private theorem gx_exit {A C D X X' : Point} (hS : 0 < turn A C D) (h1 : 0 < turn A C X)
    (h2 : 0 < turn C D X) (h3 : 0 < turn D A X)
    (hout : ¬ (0 < turn A C X' ∧ 0 < turn C D X' ∧ 0 < turn D A X')) :
    ∃ z ∈ Segment X X', z ∈ Segment A C ∨ z ∈ Segment C D ∨ z ∈ Segment D A := by
  let g : ℝ → ℝ := fun t => min (min ((1 - t) * turn A C X + t * turn A C X')
    ((1 - t) * turn C D X + t * turn C D X')) ((1 - t) * turn D A X + t * turn D A X')
  have hg : Continuous g := by
    refine Continuous.min (Continuous.min ?_ ?_) ?_ <;> fun_prop
  have g0 : 0 ≤ g 0 := by
    simp only [g, sub_zero, one_mul, zero_mul, add_zero]
    exact (lt_min (lt_min h1 h2) h3).le
  have g1 : g 1 ≤ 0 := by
    simp only [g, sub_self, zero_mul, one_mul, zero_add]
    by_contra! hc
    exact hout ⟨(lt_min_iff.mp (lt_min_iff.mp hc).1).1, (lt_min_iff.mp (lt_min_iff.mp hc).1).2,
      (lt_min_iff.mp hc).2⟩
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn ⟨g1, g0⟩
  have hz : mix X X' t ∈ Segment X X' := segment_iff.mpr ⟨t, ht, rfl⟩
  refine ⟨mix X X' t, hz, ?_⟩
  have e1 := turn_mix A C X X' t
  have e2 := turn_mix C D X X' t
  have e3 := turn_mix D A X X' t
  have r1 : turn A C D = turn C D A := turn_rot A C D
  have r2 : turn A C D = turn D A C := (turn_rot D A C).symm
  simp only [g] at hgt
  have l1 : 0 ≤ turn A C (mix X X' t) := e1 ▸ hgt ▸ (min_le_left _ _).trans (min_le_left _ _)
  have l2 : 0 ≤ turn C D (mix X X' t) := e2 ▸ hgt ▸ (min_le_left _ _).trans (min_le_right _ _)
  have l3 : 0 ≤ turn D A (mix X X' t) := e3 ▸ hgt ▸ min_le_right _ _
  rcases min_choice (min ((1 - t) * turn A C X + t * turn A C X')
    ((1 - t) * turn C D X + t * turn C D X')) ((1 - t) * turn D A X + t * turn D A X') with
    k | k <;> rw [k] at hgt
  · rcases min_choice ((1 - t) * turn A C X + t * turn A C X')
      ((1 - t) * turn C D X + t * turn C D X') with k' | k' <;> rw [k'] at hgt
    · exact .inl (gx_side hS (e1.trans hgt) l2 l3)
    · exact .inr (.inl (gx_side (r1 ▸ hS) (e2.trans hgt) l3 l1))
  · exact .inr (.inr (gx_side (r2 ▸ hS) (e3.trans hgt) l1 l2))

/-- A segment from the apex `A` into the angle `C A D` that ends beyond the line `C D` crosses
the side `[C, D]`. -/
private theorem gx_cross_side {A C D Y : Point} (hS : 0 < turn A C D) (h1 : 0 < turn A C Y)
    (h2 : 0 < turn D A Y) (h3 : turn C D Y ≤ 0) : ∃ z ∈ Segment A Y, z ∈ Segment C D := by
  have r1 : turn A C D = turn C D A := turn_rot A C D
  have hpos : 0 < turn C D A - turn C D Y := by linarith
  set t := turn C D A / (turn C D A - turn C D Y) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have t1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
  refine ⟨mix A Y t, segment_iff.mpr ⟨t, ⟨t0, t1⟩, rfl⟩, gx_side (r1 ▸ hS) ?_ ?_ ?_⟩
  · rw [turn_mix, ht]
    field_simp
    ring
  · rw [turn_mix, show turn D A A = 0 by simp only [turn]; ring]
    nlinarith
  · rw [turn_mix, show turn A C A = 0 by simp only [turn]; ring]
    nlinarith

/-- The turn at `o` from `x` to `y` as a determinant with the reversed direction `o - y`. -/
private theorem gx_det_left (o x y : Point) : det2 (o - y) (x - o) = turn o x y := by
  simp only [turn, det2, Prod.fst_sub, Prod.snd_sub]
  ring

/-- In a finite saturated drawing, a half-plane at `A` free of neighbours is free of vertices. -/
private theorem gx_hull {α : Type} [Finite α] {T : SimpleGraph α} {r : α → Point}
    (hs : Saturated r T) {A : α} {d : Point} (h : ∀ w, T.Adj A w → ¬ 0 < det2 d (r w - r A)) :
    ∀ u, ¬ 0 < det2 d (r u - r A) := fun _ hu => by
  obtain ⟨w, hw, hp⟩ := hs.visible hu
  exact h w hw hp

/-- At a vertex `A` of a saturated drawing and a point `Y ≠ r A` not collinear with any edge
incident to `A`, either a closed half-plane through `A` holds all vertices, or a consecutive
sector at `A` contains `Y` strictly. -/
private theorem gx_hull_or_sector {α : Type} [Finite α] {T : SimpleGraph α} {r : α → Point}
    (hs : Saturated r T) (A : α) (Y : Point) (hYA : Y ≠ r A)
    (hY : ∀ c, T.Adj A c → turn (r A) (r c) Y ≠ 0) :
    (∃ d : Point, d ≠ 0 ∧ ∀ u, ¬ 0 < det2 d (r u - r A)) ∨
      ∃ c d, Sector r T A c d ∧ 0 < turn (r A) (r c) Y ∧ 0 < turn (r A) Y (r d) := by
  by_cases hR : ∃ c, T.Adj A c ∧ 0 < turn (r A) (r c) Y
  swap
  · refine .inl ⟨r A - Y, sub_ne_zero.mpr hYA.symm, gx_hull hs fun w hw h => hR ⟨w, hw, ?_⟩⟩
    rwa [gx_det_left] at h
  by_cases hL : ∃ d, T.Adj A d ∧ 0 < turn (r A) Y (r d)
  swap
  · exact .inl ⟨Y - r A, sub_ne_zero.mpr hYA, gx_hull hs fun w hw h => hL ⟨w, hw, h⟩⟩
  obtain ⟨-, c, ⟨hc, hcY⟩, hcmax⟩ := extremes (fun c => T.Adj A c ∧ 0 < turn (r A) (r c) Y)
    (fun c => r c - r A) (r A - Y) hR (fun c h => by rw [gx_det_left]; exact h.2)
  obtain ⟨⟨d, ⟨hd, hdY⟩, hdmin⟩, -⟩ := extremes (fun d => T.Adj A d ∧ 0 < turn (r A) Y (r d))
    (fun d => r d - r A) (Y - r A) hL (fun d h => h.2)
  by_cases hcd : 0 < turn (r A) (r c) (r d)
  · refine .inr ⟨c, d, ⟨hc, hd, hcd, fun w hw h1 h2 => ?_⟩, hcY, hdY⟩
    rcases (hY w hw).lt_or_gt with k | k
    · exact hdmin w ⟨hw, by rw [turn_swap]; linarith⟩ h2
    · exact hcmax w ⟨hw, k⟩ h1
  refine .inl ⟨r c - r A, sub_ne_zero.mpr (hs.inj.ne hc.ne.symm), gx_hull hs fun w hw h => ?_⟩
  rcases (hY w hw).lt_or_gt with k | k
  · have hwL : 0 < turn (r A) Y (r w) := by rw [turn_swap]; linarith
    have hwd : ¬ 0 < turn (r A) (r w) (r d) := hdmin w ⟨hw, hwL⟩
    have hYc : turn (r A) Y (r c) < 0 := by rw [turn_swap]; linarith
    have e := cross (Y - r A) (r c - r A) (r w - r A) (r d - r A)
    change turn (r A) Y (r w) * turn (r A) (r c) (r d) =
      turn (r A) Y (r c) * turn (r A) (r w) (r d) +
        turn (r A) Y (r d) * turn (r A) (r c) (r w) at e
    change 0 < turn (r A) (r c) (r w) at h
    have p1 := mul_nonpos_of_nonneg_of_nonpos hwL.le (not_lt.mp hcd)
    have p2 := mul_nonneg_of_nonpos_of_nonpos hYc.le (not_lt.mp hwd)
    have p3 := mul_pos hdY h
    linarith
  · exact hcmax w ⟨hw, k⟩ h

/-- For a general-position clear drawing and `U` with `3 ≤ U.card`, the induced drawing on `U`
is saturated when `U` spans at least `3|U| - 6` edges. -/
private theorem gx_trace {V : Type} [Finite V] {G : SimpleGraph V} {U : Finset V}
    {pos : V → Point} (hgen : General pos) (hcl : Clear pos G) (hU : 3 ≤ U.card)
    (hT : 3 * U.card - 6 ≤ (G.induce (U : Set V)).edgeSet.ncard) :
    Saturated (fun u : (U : Set V) => pos u.1) (G.induce (U : Set V)) := by
  classical
  cases nonempty_fintype V
  have hgT : General (fun u : (U : Set V) => pos u.1) :=
    ⟨hgen.inj.comp Subtype.val_injective, fun a b c hab hac hbc =>
      hgen.pos (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hac)
        (Subtype.val_injective.ne hbc)⟩
  have hcT : Clear (fun u : (U : Set V) => pos u.1) (G.induce (U : Set V)) := by
    intro a b c d hab hcd hne
    refine hcl hab hcd fun e => hne ?_
    rcases Set.pair_eq_pair_iff.mp e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Subtype.ext h1, Subtype.ext h2, Set.pair_comm]
  obtain ⟨H, hle, hsat⟩ := (hcT.separate hgT.inj).complete hgT
  have hplan : H.IsPlanar :=
    .inr ⟨_, hsat.inj, fun _ _ h => hsat.inj.ne h.ne, hsat.clear⟩
  have hcard : Fintype.card (U : Set V) = U.card := by simp
  have hb := (IsPlanar.degree_sum_bounds H hplan (by omega)).1
  rw [sum_degrees_eq_twice_card_edges, hcard] at hb
  have hH : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have heq := Set.eq_of_subset_of_ncard_le (edgeSet_subset_edgeSet.mpr hle) (by omega)
    (Set.toFinite H.edgeSet)
  rw [edgeSet_inj] at heq
  rwa [heq]

/-- If the edge `v v'` meets the edge `s t` and `pos v` is off the line `s t`, then `v'` is an
endpoint of `s t`. -/
private theorem gx_hit {V : Type} {G : SimpleGraph V} {pos : V → Point}
    (hinj : Function.Injective pos) (hcl : Clear pos G) {v v' s t : V} (h : G.Adj v v')
    (hst : G.Adj s t) (hvs : v ≠ s) (hvt : v ≠ t) (hp : turn (pos s) (pos t) (pos v) ≠ 0)
    {z : Point} (hz : z ∈ Segment (pos v) (pos v')) (hz' : z ∈ Segment (pos s) (pos t)) :
    v' = s ∨ v' = t := by
  have hne : ({v, v'} : Set V) ≠ {s, t} := fun e => by
    rcases Set.pair_eq_pair_iff.mp e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hvs h1
    · exact hvt h1
  obtain ⟨h1, h2⟩ := hcl h hst hne ⟨hz, hz'⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with rfl | rfl
  · exact absurd (turn_zero hz') hp
  · exact h2.imp (fun e => hinj e) (fun e => hinj e)

/-- A walk to `b ∈ U` with no other vertex in `U` cannot start in a region `In` free of `U` that
it can only leave through vertices of `U` other than `b`. -/
private theorem gx_walk {V : Type} {G : SimpleGraph V} {U : Finset V} {b : V} (In : V → Prop)
    (hb : b ∈ U) (hnot : ∀ v, In v → v ∉ U)
    (hexit : ∀ v v', In v → G.Adj v v' → ¬ In v' → v' ∈ U ∧ v' ≠ b) {v : V} (w : G.Walk v b)
    (hw : ∀ x ∈ w.support, x ≠ b → x ∉ U) (hv : In v) : False := by
  induction w with
  | nil => exact hnot _ hv hb
  | @cons _ v' _ h w' ih =>
    by_cases hin : In v'
    · exact ih hb hexit (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hin
    · obtain ⟨hU, hne⟩ := hexit _ _ hv h hin
      exact hw _ (List.mem_cons_of_mem _ w'.start_mem_support) hne hU

/-- The empty triangle argument: no such walk starts inside a sector at `A`. -/
private theorem gx_core {V : Type} [Finite V] {G : SimpleGraph V} {U : Finset V}
    {pos : V → Point} (hgen : General pos) (hcl : Clear pos G)
    (hs : Saturated (fun u : (U : Set V) => pos u.1) (G.induce (U : Set V)))
    {A C D : (U : Set V)}
    (hsec : Sector (fun u : (U : Set V) => pos u.1) (G.induce (U : Set V)) A C D)
    {b y : V} (hb : b ∈ U) (hab : A.1 ≠ b) (hn : ¬ G.Adj A.1 b) (hay : G.Adj A.1 y)
    (hcy : 0 < turn (pos A.1) (pos C.1) (pos y)) (hdy : 0 < turn (pos A.1) (pos y) (pos D.1))
    (w : G.Walk y b) (hw : ∀ v ∈ w.support, v ≠ b → v ∉ U) : False := by
  obtain ⟨a, ha⟩ := A
  obtain ⟨c, hc⟩ := C
  obtain ⟨d, hd⟩ := D
  have hac : G.Adj a c := hsec.fst
  have had : G.Adj a d := hsec.snd
  have hcd : G.Adj c d := hsec.close hs
  have hS : 0 < turn (pos a) (pos c) (pos d) := hsec.pos
  let In : V → Prop := fun v => 0 < turn (pos a) (pos c) (pos v) ∧
    0 < turn (pos c) (pos d) (pos v) ∧ 0 < turn (pos d) (pos a) (pos v)
  have hnot : ∀ v, In v → v ∉ U := fun v hv hvU =>
    hsec.empty hs (x := ⟨v, hvU⟩) hv.1 (turn_rot (pos d) (pos a) (pos v) ▸ hv.2.2) hv.2.1
  have hyb : y ≠ b := fun e => hn (e ▸ hay)
  have hyU : y ∉ U := hw y w.start_mem_support hyb
  have hcb : c ≠ b := fun e => hn (e ▸ hac)
  have hdb : d ≠ b := fun e => hn (e ▸ had)
  have hda : turn (pos d) (pos a) (pos y) = turn (pos a) (pos y) (pos d) := turn_rot _ _ _
  have hyin : 0 < turn (pos c) (pos d) (pos y) := by
    by_contra hle
    obtain ⟨z, hz1, hz2⟩ := gx_cross_side hS hcy (hda ▸ hdy) (not_lt.mp hle)
    have hyc : y ≠ c := fun e => hyU (e ▸ hc)
    have hyd : y ≠ d := fun e => hyU (e ▸ hd)
    rcases gx_hit hgen.inj hcl hay.symm hcd hyc hyd (hgen.pos hcd.ne hyc.symm hyd.symm)
      ((segment_comm _ _).subset hz1) hz2 with e | e
    · exact hac.ne e
    · exact had.ne e
  refine gx_walk In hb hnot (fun v v' hv h hin => ?_) w hw ⟨hcy, hyin, hda ▸ hdy⟩
  have hvU := hnot v hv
  have hva : v ≠ a := fun e => hvU (e ▸ ha)
  have hvc : v ≠ c := fun e => hvU (e ▸ hc)
  have hvd : v ≠ d := fun e => hvU (e ▸ hd)
  obtain ⟨z, hz, hside⟩ := gx_exit hS hv.1 hv.2.1 hv.2.2 hin
  have hv' : v' = a ∨ v' = c ∨ v' = d := by
    rcases hside with hz' | hz' | hz'
    · rcases gx_hit hgen.inj hcl h hac hva hvc hv.1.ne' hz hz' with e | e
      · exact .inl e
      · exact .inr (.inl e)
    · exact .inr (gx_hit hgen.inj hcl h hcd hvc hvd hv.2.1.ne' hz hz')
    · rcases gx_hit hgen.inj hcl h had.symm hvd hva hv.2.2.ne' hz hz' with e | e
      · exact .inr (.inr e)
      · exact .inl e
  rcases hv' with rfl | rfl | rfl
  · exact ⟨ha, hab⟩
  · exact ⟨hc, hcb⟩
  · exact ⟨hd, hdb⟩

/-- **Lemma X.** In a straight-line planar graph, let `U` be a vertex set (at least four vertices)
whose induced subgraph has at least `3|U| - 6` edges. Two distinct non-adjacent vertices `a, b`
of `U` cannot be joined by a walk `a, y, …, b` whose vertices other than `a` and `b` lie
outside `U`. -/
private theorem lemmaX {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPlanar) (U : Finset V) (hU : 4 ≤ U.card)
    (hT : 3 * U.card - 6 ≤ (G.induce (U : Set V)).edgeSet.ncard)
    {a b y : V} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (hay : G.Adj a y) (q : G.Walk y b) (hq : ∀ v ∈ q.support, v ≠ b → v ∉ U) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨p, H, hfr, hsat, hGH⟩ := framed_completion hG
  have hgen : General (fun v : V => p (.inl v)) :=
    ⟨hsat.inj.comp Sum.inl_injective, fun _ _ _ hab hac hbc =>
      hsat.pos (Sum.inl_injective.ne hab) (Sum.inl_injective.ne hac) (Sum.inl_injective.ne hbc)⟩
  have hcl : Clear (fun v : V => p (.inl v)) G := by
    intro a b c d hab hcd hne
    refine hsat.clear (hGH hab) (hGH hcd) fun e => hne ?_
    rcases Set.pair_eq_pair_iff.mp e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Sum.inl_injective h1, Sum.inl_injective h2]
    · rw [Sum.inl_injective h1, Sum.inl_injective h2, Set.pair_comm]
  have hs := gx_trace hgen hcl (by omega) hT
  have hend : ∀ (A : (U : Set V)) (x : V), G.Adj A.1 x → x ∉ U →
      (∃ d : Point, d ≠ 0 ∧ ∀ u : (U : Set V), ¬ 0 < det2 d (p (.inl u.1) - p (.inl A.1))) ∨
      ∃ C D, Sector (fun u : (U : Set V) => p (.inl u.1)) (G.induce (U : Set V)) A C D ∧
        0 < turn (p (.inl A.1)) (p (.inl C.1)) (p (.inl x)) ∧
        0 < turn (p (.inl A.1)) (p (.inl x)) (p (.inl D.1)) := fun A x hx hxU =>
    gx_hull_or_sector hs A _ (hgen.inj.ne hx.ne.symm) fun C hC =>
      hgen.pos (induce_adj.mp hC).ne hx.ne fun e => hxU (e ▸ C.2)
  have hyb : y ≠ b := fun e => hn (e ▸ hay)
  rcases hend ⟨a, ha⟩ y hay (hq y q.start_mem_support hyb) with hA | ⟨C, D, hsec, h1, h2⟩
  swap
  · exact gx_core hgen hcl hs hsec hb hab hn hay h1 h2 q hq
  have hpath := q.bypass_isPath.reverse
  obtain ⟨z, hbz, w, hw⟩ :=
    Walk.not_nil_iff.mp (Walk.not_nil_of_ne hyb.symm : ¬ q.bypass.reverse.Nil)
  rw [hw] at hpath
  have hbw : b ∉ w.support := ((Walk.cons_isPath_iff _ _).mp hpath).2
  have hsupp : ∀ v ∈ w.support, v ∈ q.support := fun v hv =>
    q.support_bypass_subset_support (by
      rw [← List.mem_reverse, ← Walk.support_reverse, hw]
      exact List.mem_cons_of_mem _ hv)
  have hzU : z ∉ U :=
    hq z (hsupp z w.start_mem_support) fun e => hbw (e ▸ w.start_mem_support)
  rcases hend ⟨b, hb⟩ z hbz hzU with hB | ⟨C, D, hsec, h1, h2⟩
  · have hinj : Function.Injective (Sum.map (fun u : (U : Set V) => u.1) (@id (Fin 3))) :=
      Subtype.val_injective.sumMap Function.injective_id
    have hcard : Fintype.card (U : Set V) = U.card := by simp
    refine hn (lemmaHull (T := G.induce (U : Set V)) (P := fun x => p (Sum.map Subtype.val id x))
      ⟨fun i => hfr.fixed i, fun v => hfr.inside v.1⟩
      ⟨hsat.inj.comp hinj, fun _ _ _ hxy hxz hyz =>
        hsat.pos (hinj.ne hxy) (hinj.ne hxz) (hinj.ne hyz)⟩ hs (by omega) (by rw [hcard]; exact hT)
      (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (fun e => hab (congrArg Subtype.val e)) hA hB)
  · refine gx_core hgen hcl hs hsec ha hab.symm (fun h => hn h.symm) hbz h1 h2
      (w.concat hay.symm) fun v hv hva => ?_
    rw [Walk.support_concat] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hq v (hsupp v hv) fun e => hbw (e ▸ hv)
    · exact absurd (List.mem_singleton.mp hv) hva

end LemmaX

section Book

open SimpleGraph

open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted

/-- Interleaving test of two position pairs, in either orientation of each pair. -/
private def crossesB (x₁ x₂ y₁ y₂ : ℕ) : Bool :=
  [(x₁, x₂), (x₂, x₁)].any fun p => [(y₁, y₂), (y₂, y₁)].any fun r =>
    (decide (p.1 < r.1) && decide (r.1 < p.2) && decide (p.2 < r.2)) ||
      (decide (r.1 < p.1) && decide (p.1 < r.2) && decide (r.2 < p.2))

/-- An interleaving of the two pairs, in some orientation of each, is detected by `crossesB`. -/
private theorem gb_crossesB {a b c d v w x y : ℕ} (h1 : v = a ∧ w = b ∨ v = b ∧ w = a)
    (h2 : x = c ∧ y = d ∨ x = d ∧ y = c)
    (h : (v < x ∧ x < w ∧ w < y) ∨ (x < v ∧ v < y ∧ y < w)) : crossesB a b c d = true := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> simp [crossesB, h₁, h₂, h₃]

/-- Two distinct points of an edge of `Fin N` whose values form the pair `(t.1, t.2.1)`. -/
private theorem gb_pair {N : ℕ} {e : Sym2 (Fin N)} {v w : Fin N} {t : ℕ × ℕ × Bool}
    (hv : v ∈ e) (hw : w ∈ e) (hvw : v ≠ w) (he : Sym2.map Fin.val e = s(t.1, t.2.1))
    (pos : ℕ → ℕ) :
    pos v = pos t.1 ∧ pos w = pos t.2.1 ∨ pos v = pos t.2.1 ∧ pos w = pos t.1 := by
  rw [(Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩, Sym2.map_mk, Sym2.eq_iff] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- Every edge of the graph of an edge list comes from some entry of the list. -/
private theorem gb_entry {N : ℕ} {es : List (ℕ × ℕ × Bool)} {f : Sym2 (Fin N)}
    (hf : f ∈ (Cslib.Complexity.Karp.edgeGraph N (es.map fun e => (e.1, e.2.1))).edgeSet) :
    ∃ t ∈ es, Sym2.map Fin.val f = s(t.1, t.2.1) := by
  induction f using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at hf
    obtain ⟨-, h | h⟩ := hf
    · obtain ⟨t, ht, hte⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj hte
      exact ⟨t, ht, by rw [Sym2.map_mk, h1, h2]⟩
    · obtain ⟨t, ht, hte⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj hte
      exact ⟨t, ht, by rw [Sym2.map_mk, h1, h2, Sym2.eq_swap]⟩

/-- A list of edges `(u, v, page)` with spine positions `pos`, checked pairwise, gives a two-page
book embedding of the graph of the edge list on `Fin N`. -/
private theorem book_of_list (N : ℕ) (es : List (ℕ × ℕ × Bool)) (pos : ℕ → ℕ)
    (hinj : ∀ x < N, ∀ y < N, pos x = pos y → x = y)
    (hchk : ∀ e ∈ es, ∀ e' ∈ es, e.2.2 = e'.2.2 →
      crossesB (pos e.1) (pos e.2.1) (pos e'.1) (pos e'.2.1) = false) :
    HasBookEmbedding (Cslib.Complexity.Karp.edgeGraph N (es.map fun e => (e.1, e.2.1))) 2 := by
  classical
  refine ⟨fun v => pos v, fun v w h => Fin.ext (hinj _ v.2 _ w.2 h),
    fun f => if h : ∃ t ∈ es, Sym2.map Fin.val f.1 = s(t.1, t.2.1) then
      (if h.choose.2.2 then 1 else 0) else 0, ?_⟩
  rintro e₁ e₂ ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hpat⟩ hcol
  have h₁ := gb_entry e₁.2
  have h₂ := gb_entry e₂.2
  simp only [dite_eq_left h₁, dite_eq_left h₂] at hcol
  obtain ⟨ht₁, he₁⟩ := h₁.choose_spec
  obtain ⟨ht₂, he₂⟩ := h₂.choose_spec
  have hpg : h₁.choose.2.2 = h₂.choose.2.2 := by
    revert hcol
    cases h₁.choose.2.2 <;> cases h₂.choose.2.2 <;> simp
  have := hchk _ ht₁ _ ht₂ hpg
  rw [gb_crossesB (gb_pair hv hw hvw he₁ pos) (gb_pair hx hy hxy he₂ pos) hpat] at this
  exact Bool.noConfusion this

/-- A graph `T` with pendant triangles: for each `i : Fin r` two new vertices `(i, false)`,
`(i, true)` adjacent to each other and to the anchor `anc i`; plus isolated vertices `β`. -/
private def pendExt {α β : Type} (T : SimpleGraph α) {r : ℕ} (anc : Fin r → α) :
    SimpleGraph ((α ⊕ (Fin r × Bool)) ⊕ β) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | .inl (.inl u), .inl (.inl v) => T.Adj u v
    | .inl (.inl u), .inl (.inr (i, _)) => u = anc i
    | .inl (.inr (i, false)), .inl (.inr (j, true)) => i = j
    | _, _ => False

/-- Lexicographic comparison of `B * a + m` for digits `m < B`. -/
private theorem gb_lex {B a m b n : ℕ} (hm : m < B) (hn : n < B) :
    B * a + m < B * b + n ↔ a < b ∨ a = b ∧ m < n := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_left B hab
      rw [Nat.mul_succ] at this
      omega
  · rintro (hab | ⟨rfl, hmn⟩)
    · have := Nat.mul_le_mul_left B hab
      rw [Nat.mul_succ] at this
      omega
    · omega

/-- Key shape of a pendant edge: both ends on the same block, with digits `0` and a positive
digit, or two consecutive digits. -/
private def gb_Pd (a m b n : ℕ) : Prop :=
  a = b ∧ (m = 0 ∧ 0 < n ∨ n = 0 ∧ 0 < m ∨ n = m + 1 ∨ m = n + 1)

/-- Key shape of any edge: an edge of `T` (both digits `0`) or a pendant edge. -/
private def gb_S (a m b n : ℕ) : Prop :=
  m = 0 ∧ n = 0 ∨ gb_Pd a m b n

private theorem gb_Pd_symm {a m b n : ℕ} (h : gb_Pd a m b n) : gb_Pd b n a m := by
  unfold gb_Pd at *
  omega

private theorem gb_S_symm {a m b n : ℕ} (h : gb_S a m b n) : gb_S b n a m := by
  unfold gb_S at *
  rcases h with h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (gb_Pd_symm h)

/-- A pendant edge never interleaves with an edge of either shape. -/
private theorem gb_arith {B a₁ m₁ a₂ m₂ a₃ m₃ a₄ m₄ : ℕ} (h₁ : m₁ < B) (h₂ : m₂ < B)
    (h₃ : m₃ < B) (h₄ : m₄ < B) (hP : gb_Pd a₁ m₁ a₂ m₂) (hS : gb_S a₃ m₃ a₄ m₄) :
    ¬ ((B * a₁ + m₁ < B * a₃ + m₃ ∧ B * a₃ + m₃ < B * a₂ + m₂ ∧
        B * a₂ + m₂ < B * a₄ + m₄) ∨
      (B * a₃ + m₃ < B * a₁ + m₁ ∧ B * a₁ + m₁ < B * a₄ + m₄ ∧
        B * a₄ + m₄ < B * a₂ + m₂)) := by
  rw [gb_lex h₁ h₃, gb_lex h₃ h₂, gb_lex h₂ h₄, gb_lex h₃ h₁, gb_lex h₁ h₄, gb_lex h₄ h₂]
  unfold gb_S gb_Pd at *
  omega

/-- A symmetric relation on the ends of an edge holds for any two distinct points of it. -/
private theorem gb_mem_symm {V : Type} (Q : V → V → Prop) (hQ : ∀ a b, Q a b → Q b a)
    {p q v w : V} (hv : v ∈ s(p, q)) (hw : w ∈ s(p, q)) (hvw : v ≠ w) (h : Q p q) : Q v w := by
  rw [Sym2.mem_iff] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl hvw
  · exact h
  · exact hQ _ _ h
  · exact absurd rfl hvw

/-- A pendant edge does not cross any edge (pendant edge first). -/
private theorem gb_nocross {V : Type} (key : V → ℕ × ℕ) {B : ℕ} (hB : ∀ z, (key z).2 < B)
    {p q p' q' : V} (h1 : gb_Pd (key p).1 (key p).2 (key q).1 (key q).2)
    (h2 : gb_S (key p').1 (key p').2 (key q').1 (key q').2) :
    ¬ IsCrossing (fun a b => B * (key a).1 + (key a).2 < B * (key b).1 + (key b).2)
      s(p, q) s(p', q') := by
  rintro ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hpat⟩
  exact gb_arith (hB v) (hB w) (hB x) (hB y)
    (gb_mem_symm (fun a b => gb_Pd (key a).1 (key a).2 (key b).1 (key b).2)
      (fun _ _ => gb_Pd_symm) hv hw hvw h1)
    (gb_mem_symm (fun a b => gb_S (key a).1 (key a).2 (key b).1 (key b).2)
      (fun _ _ => gb_S_symm) hx hy hxy h2) hpat

/-- A pendant edge does not cross any edge (pendant edge second). -/
private theorem gb_nocross' {V : Type} (key : V → ℕ × ℕ) {B : ℕ} (hB : ∀ z, (key z).2 < B)
    {p q p' q' : V} (h1 : gb_Pd (key p).1 (key p).2 (key q).1 (key q).2)
    (h2 : gb_S (key p').1 (key p').2 (key q').1 (key q').2) :
    ¬ IsCrossing (fun a b => B * (key a).1 + (key a).2 < B * (key b).1 + (key b).2)
      s(p', q') s(p, q) := by
  rintro ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hpat⟩
  exact gb_arith (hB x) (hB y) (hB v) (hB w)
    (gb_mem_symm (fun a b => gb_Pd (key a).1 (key a).2 (key b).1 (key b).2)
      (fun _ _ => gb_Pd_symm) hx hy hxy h1)
    (gb_mem_symm (fun a b => gb_S (key a).1 (key a).2 (key b).1 (key b).2)
      (fun _ _ => gb_S_symm) hv hw hvw h2) hpat.symm

/-- Crossings of images of edges under a map give crossings of the edges. -/
private theorem gb_cross_map {V W : Type} (f : V → W) (R : W → W → Prop) (R' : V → V → Prop)
    (hR : ∀ a b, R (f a) (f b) → R' a b) {e₁ e₂ : Sym2 V}
    (h : IsCrossing R (Sym2.map f e₁) (Sym2.map f e₂)) : IsCrossing R' e₁ e₂ := by
  obtain ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hpat⟩ := h
  obtain ⟨v, hv', rfl⟩ := Sym2.mem_map.1 hv
  obtain ⟨w, hw', rfl⟩ := Sym2.mem_map.1 hw
  obtain ⟨x, hx', rfl⟩ := Sym2.mem_map.1 hx
  obtain ⟨y, hy', rfl⟩ := Sym2.mem_map.1 hy
  refine ⟨v, w, x, y, hv', hw', fun h => hvw (h ▸ rfl), hx', hy', fun h => hxy (h ▸ rfl), ?_⟩
  rcases hpat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hR _ _ h1, hR _ _ h2, hR _ _ h3⟩
  · exact Or.inr ⟨hR _ _ h1, hR _ _ h2, hR _ _ h3⟩

/-- Spine keys `(block, digit)` of the vertices of `pendExt`. -/
private def gb_key {α β : Type} {r : ℕ} (pos : α → ℕ) (anc : Fin r → α) (M : ℕ) (e : β → ℕ) :
    (α ⊕ (Fin r × Bool)) ⊕ β → ℕ × ℕ
  | .inl (.inl u) => (pos u, 0)
  | .inl (.inr (i, b)) => (pos (anc i), if b then 2 * (i : ℕ) + 2 else 2 * (i : ℕ) + 1)
  | .inr x => (M + 1 + e x, 0)

private theorem gb_key_lt {α β : Type} {r : ℕ} (pos : α → ℕ) (anc : Fin r → α) (M : ℕ)
    (e : β → ℕ) (z : (α ⊕ (Fin r × Bool)) ⊕ β) : (gb_key pos anc M e z).2 < 2 * r + 2 := by
  rcases z with ((u | ⟨i, _ | _⟩) | x) <;>
    simp only [gb_key, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem gb_key_inj {α β : Type} {r : ℕ} {pos : α → ℕ} (hpos : Function.Injective pos)
    (anc : Fin r → α) {M : ℕ} (hM : ∀ u, pos u ≤ M) {e : β → ℕ} (he : Function.Injective e) :
    Function.Injective (gb_key pos anc M e) := by
  rintro ((u | ⟨i, _ | _⟩) | x) ((v | ⟨j, _ | _⟩) | y) h <;>
    simp only [gb_key, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, and_true] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_true]
  all_goals first
    | omega
    | exact hpos h
    | exact he (by omega)
    | (have := hM u; omega)
    | (have := hM v; omega)

/-- Equal positions `B * a + m` with digits `m < B` have equal keys. -/
private theorem gb_eq_of {B : ℕ} {k k' : ℕ × ℕ} (hk : k.2 < B) (hk' : k'.2 < B)
    (h : B * k.1 + k.2 = B * k'.1 + k'.2) : k = k' := by
  have h1 : ¬ (k.1 < k'.1 ∨ k.1 = k'.1 ∧ k.2 < k'.2) := fun h' =>
    absurd h ((gb_lex hk hk').2 h').ne
  have h2 : ¬ (k'.1 < k.1 ∨ k'.1 = k.1 ∧ k'.2 < k.2) := fun h' =>
    absurd h ((gb_lex hk' hk).2 h').ne'
  exact Prod.ext (by omega) (by omega)

/-- Edges of `pendExt` are edges of `T` or have the pendant key shape. -/
private theorem gb_shape {α β : Type} (T : SimpleGraph α) {r : ℕ} (anc : Fin r → α)
    (pos : α → ℕ) (M : ℕ) (e : β → ℕ) {p q : (α ⊕ (Fin r × Bool)) ⊕ β}
    (h : (pendExt (β := β) T anc).Adj p q) :
    (∃ u v, T.Adj u v ∧ p = .inl (.inl u) ∧ q = .inl (.inl v)) ∨
      gb_Pd (gb_key pos anc M e p).1 (gb_key pos anc M e p).2 (gb_key pos anc M e q).1
        (gb_key pos anc M e q).2 := by
  rw [pendExt, fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h <;>
    rcases p with ((u | ⟨i, _ | _⟩) | x) <;> rcases q with ((v | ⟨j, _ | _⟩) | y) <;>
    simp only at h
  all_goals first
    | exact Or.inl ⟨_, _, h, rfl, rfl⟩
    | exact Or.inl ⟨_, _, h.symm, rfl, rfl⟩
    | (subst h
       exact Or.inr ⟨rfl, by simp only [gb_key, Bool.false_eq_true, ↓reduceIte, true_and]; omega⟩)
    | (subst h
       exact Or.inr ⟨rfl, by simp only [gb_key, Bool.false_eq_true, ↓reduceIte, or_true, true_or]⟩)

/-- Every edge of `pendExt` has one of the two key shapes. -/
private theorem gb_edge_S {α β : Type} (T : SimpleGraph α) {r : ℕ} (anc : Fin r → α)
    (pos : α → ℕ) (M : ℕ) (e : β → ℕ) (f : (pendExt (β := β) T anc).edgeSet) :
    ∃ p q, f.1 = s(p, q) ∧ gb_S (gb_key pos anc M e p).1 (gb_key pos anc M e p).2
      (gb_key pos anc M e q).1 (gb_key pos anc M e q).2 := by
  obtain ⟨f, hf⟩ := f
  induction f using Sym2.ind with
  | _ p q =>
    refine ⟨p, q, rfl, ?_⟩
    rcases gb_shape T anc pos M e ((mem_edgeSet _).1 hf) with ⟨u, v, -, rfl, rfl⟩ | h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h

/-- An edge of `pendExt` that is not an edge of `T` has the pendant key shape. -/
private theorem gb_edge_Pd {α β : Type} (T : SimpleGraph α) {r : ℕ} (anc : Fin r → α)
    (pos : α → ℕ) (M : ℕ) (e : β → ℕ) (f : (pendExt (β := β) T anc).edgeSet)
    (hf : ¬ ∃ g : T.edgeSet,
      Sym2.map (fun u => (Sum.inl (Sum.inl u) : (α ⊕ (Fin r × Bool)) ⊕ β)) g.1 = f.1) :
    ∃ p q, f.1 = s(p, q) ∧ gb_Pd (gb_key pos anc M e p).1 (gb_key pos anc M e p).2
      (gb_key pos anc M e q).1 (gb_key pos anc M e q).2 := by
  obtain ⟨f, hf'⟩ := f
  induction f using Sym2.ind with
  | _ p q =>
    refine ⟨p, q, rfl, ?_⟩
    rcases gb_shape T anc pos M e ((mem_edgeSet _).1 hf') with ⟨u, v, huv, rfl, rfl⟩ | h
    · exact absurd ⟨⟨s(u, v), huv⟩, rfl⟩ hf
    · exact h

/-- Pendant triangles and isolated vertices keep a two-page book embeddable graph planar. -/
private theorem pendExt_planar {α β : Type} [Finite α] [Finite β] (T : SimpleGraph α)
    (hT : HasBookEmbedding T 2) {r : ℕ} (anc : Fin r → α) :
    (pendExt (β := β) T anc).IsPlanar := by
  classical
  obtain ⟨pos, inj, page, pages⟩ := hT
  obtain ⟨M, hM⟩ := (Set.finite_range pos).bddAbove
  obtain ⟨e, he⟩ := Countable.exists_injective_nat β
  have hkey := gb_key_inj inj anc (fun u => hM ⟨u, rfl⟩) he
  have hlt := gb_key_lt pos anc M e
  apply MathlibExt.GraphTheory.HamiltonianBook.planar_of_book
  refine ⟨fun z => (2 * r + 2) * (gb_key pos anc M e z).1 + (gb_key pos anc M e z).2,
    fun z z' h => hkey (gb_eq_of (hlt z) (hlt z') h),
    fun f => if h : ∃ g : T.edgeSet,
      Sym2.map (fun u => (Sum.inl (Sum.inl u) : (α ⊕ (Fin r × Bool)) ⊕ β)) g.1 = f.1 then
        page h.choose else 0, ?_⟩
  intro e₁ e₂ hcr
  by_cases h₁ : ∃ g : T.edgeSet,
      Sym2.map (fun u => (Sum.inl (Sum.inl u) : (α ⊕ (Fin r × Bool)) ⊕ β)) g.1 = e₁.1
  · by_cases h₂ : ∃ g : T.edgeSet,
        Sym2.map (fun u => (Sum.inl (Sum.inl u) : (α ⊕ (Fin r × Bool)) ⊕ β)) g.1 = e₂.1
    · simp only [dite_eq_left h₁, dite_eq_left h₂]
      apply pages
      refine gb_cross_map (fun u => (Sum.inl (Sum.inl u) : (α ⊕ (Fin r × Bool)) ⊕ β))
        (fun a b => (2 * r + 2) * (gb_key pos anc M e a).1 + (gb_key pos anc M e a).2 <
          (2 * r + 2) * (gb_key pos anc M e b).1 + (gb_key pos anc M e b).2) _ ?_ ?_
      · intro a b h
        rcases (gb_lex (m := 0) (n := 0) (by omega) (by omega)).1 h with h | ⟨-, h⟩
        · exact h
        · exact absurd h (lt_irrefl 0)
      · rw [h₁.choose_spec, h₂.choose_spec]
        exact hcr
    · exfalso
      obtain ⟨p, q, hpq, hP⟩ := gb_edge_Pd T anc pos M e e₂ h₂
      obtain ⟨p', q', hpq', hS⟩ := gb_edge_S T anc pos M e e₁
      rw [hpq, hpq'] at hcr
      exact gb_nocross' (gb_key pos anc M e) hlt hP hS hcr
  · exfalso
    obtain ⟨p, q, hpq, hP⟩ := gb_edge_Pd T anc pos M e e₁ h₁
    obtain ⟨p', q', hpq', hS⟩ := gb_edge_S T anc pos M e e₂
    rw [hpq, hpq'] at hcr
    exact gb_nocross (gb_key pos anc M e) hlt hP hS hcr

end Book

section Greedy

/-! ## Greedy labels -/

/-- Equal or joined by a listed pair in either orientation. -/
private def near (es : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  x == y || es.contains (x, y) || es.contains (y, x)

/-- Two pairs conflict when an endpoint of one is near an endpoint of the other. -/
private def conflict (es : List (ℕ × ℕ)) (f e : ℕ × ℕ) : Bool :=
  near es f.1 e.1 || near es f.1 e.2 || near es f.2 e.1 || near es f.2 e.2

/-- The number of labels. -/
private def numLabels : ℕ := 19

/-- The least label below `numLabels` outside `used`, or `numLabels` if there is none. -/
private def gg_firstFree (used : List ℕ) : ℕ :=
  ((List.range numLabels).filter fun l => !decide (l ∈ used)).headD numLabels

/-- The labels of the entries of `R` that conflict with `e`. -/
private def gg_used (E : List (ℕ × ℕ)) (R : List ((ℕ × ℕ) × ℕ)) (e : ℕ × ℕ) : List ℕ :=
  (R.filter fun p => conflict E p.1 e).map Prod.snd

/-- One greedy step: append `e` with the least label not used by a conflicting earlier entry. -/
private def gg_step (acc : List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)) (e : ℕ × ℕ) :
    List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ) :=
  (acc.1, acc.2 ++ [(e, gg_firstFree (gg_used acc.1 acc.2 e))])

/-! ### The least free label -/

private theorem gg_headD_mem (L : List ℕ) (d x : ℕ) (hx : x ∈ L) : L.headD d ∈ L := by
  cases L with
  | nil => simp at hx
  | cons a t => simp

private theorem gg_firstFree_notMem (used : List ℕ) (h : gg_firstFree used < numLabels) :
    gg_firstFree used ∉ used := by
  unfold gg_firstFree at h ⊢
  generalize hL : ((List.range numLabels).filter fun l => !decide (l ∈ used)) = L at h ⊢
  cases L with
  | nil => simp at h
  | cons a t =>
    have ha : a ∈ (List.range numLabels).filter fun l => !decide (l ∈ used) := by
      rw [hL]
      exact List.mem_cons_self
    simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at ha
    simpa using ha.2

private theorem gg_firstFree_lt (used : List ℕ) (h : used.length < numLabels) :
    gg_firstFree used < numLabels := by
  obtain ⟨x, hx, hxu⟩ : ∃ x ∈ List.range numLabels, x ∉ used := by
    by_contra hc
    push Not at hc
    have := (List.nodup_range.subperm hc).length_le
    rw [List.length_range] at this
    omega
  have hm : x ∈ (List.range numLabels).filter fun l => !decide (l ∈ used) := by
    simpa [List.mem_filter] using ⟨List.mem_range.1 hx, hxu⟩
  have := gg_headD_mem _ numLabels x hm
  rw [List.mem_filter, List.mem_range] at this
  exact this.1

private theorem gg_firstFree_le (used : List ℕ) : gg_firstFree used ≤ numLabels := by
  unfold gg_firstFree
  generalize hL : ((List.range numLabels).filter fun l => !decide (l ∈ used)) = L
  cases L with
  | nil => simp
  | cons a t =>
    have ha : a ∈ (List.range numLabels).filter fun l => !decide (l ∈ used) := by
      rw [hL]
      exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range] at ha
    simpa using ha.1.le

/-! ### The fold invariant -/

/-- Every label of `R` is the least label not used by an earlier conflicting entry. -/
private def gg_Good (E : List (ℕ × ℕ)) (R : List ((ℕ × ℕ) × ℕ)) : Prop :=
  ∀ j (hj : j < R.length), R[j].2 = gg_firstFree (gg_used E (R.take j) R[j].1)

private theorem gg_good_step (E : List (ℕ × ℕ)) (R : List ((ℕ × ℕ) × ℕ)) (e : ℕ × ℕ)
    (h : gg_Good E R) : gg_Good E (gg_step (E, R) e).2 := by
  intro j hj
  simp only [gg_step, List.length_append, List.length_singleton] at hj ⊢
  rcases Nat.lt_or_ge j R.length with hjR | hjR
  · rw [List.getElem_append_left hjR, List.take_append_of_le_length hjR.le]
    exact h j hjR
  · have hjE : j = R.length := by omega
    subst hjE
    rw [List.getElem_concat_length rfl, List.take_append_length]

private theorem gg_fold_good (E : List (ℕ × ℕ)) :
    ∀ (l : List (ℕ × ℕ)) (R : List ((ℕ × ℕ) × ℕ)), gg_Good E R →
      gg_Good E (l.foldl gg_step (E, R)).2 := by
  intro l
  induction l with
  | nil => exact fun R h => h
  | cons e l ih => exact fun R h => ih _ (gg_good_step E R e h)

private theorem gg_fold_map (E : List (ℕ × ℕ)) :
    ∀ (l : List (ℕ × ℕ)) (R : List ((ℕ × ℕ) × ℕ)),
      (l.foldl gg_step (E, R)).2.map Prod.fst = R.map Prod.fst ++ l := by
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro R
    rw [List.foldl_cons]
    change (l.foldl gg_step (E, R ++ _)).2.map Prod.fst = _
    rw [ih]
    simp

/-! ### Conflicts -/

private theorem gg_near_comm (E : List (ℕ × ℕ)) (x y : ℕ) : near E x y = near E y x := by
  unfold near
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
  rw [@eq_comm _ x y]
  tauto

private theorem gg_conflict_comm (E : List (ℕ × ℕ)) (f e : ℕ × ℕ) :
    conflict E f e = conflict E e f := by
  unfold conflict
  rw [gg_near_comm E e.1 f.1, gg_near_comm E e.1 f.2, gg_near_comm E e.2 f.1,
    gg_near_comm E e.2 f.2]
  cases near E f.1 e.1 <;> cases near E f.1 e.2 <;> cases near E f.2 e.1 <;>
    cases near E f.2 e.2 <;> rfl

/-- `x` together with the other endpoints of the entries containing `x`. -/
private def gg_nbr (es : List (ℕ × ℕ)) (x : ℕ) : Finset ℕ :=
  insert x ((es.filter fun e => e.1 = x ∨ e.2 = x).map
    fun e => if e.1 = x then e.2 else e.1).toFinset

private theorem gg_card_nbr (es : List (ℕ × ℕ))
    (hdeg : ∀ x, (es.filter fun e => e.1 = x ∨ e.2 = x).length ≤ 3) (x : ℕ) :
    (gg_nbr es x).card ≤ 4 := by
  unfold gg_nbr
  have h1 := Finset.card_insert_le x ((es.filter fun e => e.1 = x ∨ e.2 = x).map
    fun e => if e.1 = x then e.2 else e.1).toFinset
  have h2 := List.toFinset_card_le ((es.filter fun e => e.1 = x ∨ e.2 = x).map
    fun e => if e.1 = x then e.2 else e.1)
  rw [List.length_map] at h2
  have h3 := hdeg x
  omega

private theorem gg_mem_nbr (es : List (ℕ × ℕ)) (x y : ℕ) (h : near es x y = true) :
    x ∈ gg_nbr es y := by
  unfold near at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  unfold gg_nbr
  rw [Finset.mem_insert, List.mem_toFinset, List.mem_map]
  rcases h with (h | h) | h
  · exact Or.inl h
  · refine Or.inr ⟨(x, y), List.mem_filter.2 ⟨h, by simp⟩, ?_⟩
    by_cases hxy : x = y <;> simp [hxy]
  · exact Or.inr ⟨(y, x), List.mem_filter.2 ⟨h, by simp⟩, by simp⟩

private theorem gg_count_le (L : List (ℕ × ℕ)) (S : Finset ℕ) :
    L.countP (fun f => decide (f.1 ∈ S ∨ f.2 ∈ S)) ≤
      ∑ x ∈ S, L.countP (fun f => decide (f.1 = x ∨ f.2 = x)) := by
  induction L with
  | nil => simp
  | cons f L ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib]
    have key : (if decide (f.1 ∈ S ∨ f.2 ∈ S) = true then 1 else 0) ≤
        ∑ x ∈ S, if decide (f.1 = x ∨ f.2 = x) = true then 1 else 0 := by
      by_cases h : f.1 ∈ S ∨ f.2 ∈ S
      · obtain ⟨x, hx, hfx⟩ : ∃ x ∈ S, f.1 = x ∨ f.2 = x := by
          rcases h with h | h
          · exact ⟨_, h, Or.inl rfl⟩
          · exact ⟨_, h, Or.inr rfl⟩
        have hs := Finset.single_le_sum
          (f := fun x => if decide (f.1 = x ∨ f.2 = x) = true then 1 else 0)
          (fun _ _ => Nat.zero_le _) hx
        simp only [hfx, decide_true, ↓reduceIte] at hs
        simpa [h] using hs
      · simp [h]
    omega

private theorem gg_conflicts_le (es : List (ℕ × ℕ)) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hdeg : ∀ x, (es.filter fun e => e.1 = x ∨ e.2 = x).length ≤ 3) (e : ℕ × ℕ)
    (he : e ∈ es) : (es.filter fun f => conflict es f e).length ≤ 18 := by
  set S := gg_nbr es e.1 ∪ gg_nbr es e.2 with hS
  have hcard : S.card ≤ 6 := by
    have h1 := Finset.card_union_add_card_inter (gg_nbr es e.1) (gg_nbr es e.2)
    rw [← hS] at h1
    have hsub : ({e.1, e.2} : Finset ℕ) ⊆ gg_nbr es e.1 ∩ gg_nbr es e.2 := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      have hn1 : near es e.1 e.2 = true := by
        simp [near, he]
      have hn2 : near es e.2 e.1 = true := by
        rw [gg_near_comm]
        exact hn1
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl
      · exact ⟨gg_mem_nbr es _ _ (by simp [near]), gg_mem_nbr es _ _ hn1⟩
      · exact ⟨gg_mem_nbr es _ _ hn2, gg_mem_nbr es _ _ (by simp [near])⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (hloop e he)] at h2
    have h3 := gg_card_nbr es hdeg e.1
    have h4 := gg_card_nbr es hdeg e.2
    omega
  have hmono : es.countP (fun f => conflict es f e) ≤
      es.countP (fun f => decide (f.1 ∈ S ∨ f.2 ∈ S)) := by
    refine List.countP_mono_left fun f _ hf => ?_
    unfold conflict at hf
    simp only [Bool.or_eq_true] at hf
    simp only [decide_eq_true_eq, hS, Finset.mem_union]
    rcases hf with ((h | h) | h) | h
    · exact Or.inl (Or.inl (gg_mem_nbr es _ _ h))
    · exact Or.inl (Or.inr (gg_mem_nbr es _ _ h))
    · exact Or.inr (Or.inl (gg_mem_nbr es _ _ h))
    · exact Or.inr (Or.inr (gg_mem_nbr es _ _ h))
  have hsum : ∑ x ∈ S, es.countP (fun f => decide (f.1 = x ∨ f.2 = x)) ≤ S.card • 3 :=
    Finset.sum_le_card_nsmul _ _ _ fun x _ => by
      rw [List.countP_eq_length_filter]
      exact hdeg x
  rw [smul_eq_mul] at hsum
  have := gg_count_le es S
  rw [← List.countP_eq_length_filter]
  omega

/-! ### The fold result -/

private theorem gg_spec (es : List (ℕ × ℕ)) :
    ∃ R : List ((ℕ × ℕ) × ℕ), R.map Prod.fst = es ∧ gg_Good es R ∧
      (es.foldl gg_step (es, [])).2.map Prod.snd = R.map Prod.snd :=
  ⟨_, by simpa using gg_fold_map es es [], gg_fold_good es es [] fun j hj => by simp at hj, rfl⟩

private theorem gg_lt_ne (es : List (ℕ × ℕ)) (R : List ((ℕ × ℕ) × ℕ)) (hG : gg_Good es R)
    {i j : ℕ} (hij : i < j) (hj : j < R.length) (hc : conflict es R[i].1 R[j].1 = true)
    (hlj : R[j].2 < numLabels) : R[i].2 ≠ R[j].2 := by
  intro heq
  have hfree := hG j hj
  rw [hfree] at hlj
  apply gg_firstFree_notMem _ hlj
  rw [← hfree, ← heq]
  unfold gg_used
  refine List.mem_map_of_mem (f := Prod.snd) (List.mem_filter.2 ⟨?_, hc⟩)
  have hi : i < (R.take j).length := by
    rw [List.length_take]
    omega
  have := List.getElem_mem hi
  rwa [List.getElem_take] at this

private theorem gg_good_lt (es : List (ℕ × ℕ)) (R : List ((ℕ × ℕ) × ℕ))
    (h1 : R.map Prod.fst = es) (h2 : gg_Good es R) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hdeg : ∀ x, (es.filter fun e => e.1 = x ∨ e.2 = x).length ≤ 3) :
    ∀ p ∈ R, p.2 < numLabels := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [h2 j hj]
  apply gg_firstFree_lt
  have he : R[j].1 ∈ es := by
    rw [← h1]
    exact List.mem_map_of_mem (List.getElem_mem hj)
  have hb := gg_conflicts_le es hloop hdeg _ he
  unfold gg_used
  rw [List.length_map]
  have hsub : (((R.take j).filter fun p => conflict es p.1 R[j].1).map Prod.fst).Sublist
      (es.filter fun f => conflict es f R[j].1) := by
    rw [show (fun p : (ℕ × ℕ) × ℕ => conflict es p.1 R[j].1) =
      (fun f => conflict es f R[j].1) ∘ Prod.fst from rfl, ← List.filter_map, List.map_take, h1]
    exact (List.take_sublist j es).filter _
  have := hsub.length_le
  rw [List.length_map] at this
  unfold numLabels
  omega

/-! ### Raw polynomial time -/

section Poly

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

private theorem gg_near_eq (E : List (ℕ × ℕ)) (x y : ℕ) :
    near E x y = (decide (x = y) || decide ((x, y) ∈ E) || decide ((y, x) ∈ E)) := by
  unfold near
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq]

private theorem gg_polyRaw_near :
    PolyRaw (fun t : List (ℕ × ℕ) × ℕ × ℕ => near t.1 t.2.1 t.2.2) :=
  PolyRaw.congr (f := fun t : List (ℕ × ℕ) × ℕ × ℕ =>
    decide (t.2.1 = t.2.2) || decide ((t.2.1, t.2.2) ∈ t.1) || decide ((t.2.2, t.2.1) ∈ t.1))
    (by fun_prop) fun t => (gg_near_eq _ _ _).symm

@[local fun_prop]
private theorem gg_polyRaw_near_comp {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {E : α → List (ℕ × ℕ)} {x y : α → ℕ} (hE : PolyRaw E) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => near (E a) (x a) (y a) :=
  PolyRaw.comp (PolyRaw.pair hE (PolyRaw.pair hx hy)) gg_polyRaw_near

@[local fun_prop]
private theorem gg_polyRaw_conflict_comp {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {E : α → List (ℕ × ℕ)} {f e : α → ℕ × ℕ} (hE : PolyRaw E) (hf : PolyRaw f)
    (he : PolyRaw e) : PolyRaw fun a => conflict (E a) (f a) (e a) := by
  unfold conflict
  fun_prop

private theorem gg_polyRaw_firstFree : PolyRaw gg_firstFree := by
  unfold gg_firstFree
  fun_prop

@[local fun_prop]
private theorem gg_polyRaw_firstFree_comp {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {u : α → List ℕ} (hu : PolyRaw u) : PolyRaw fun a => gg_firstFree (u a) :=
  PolyRaw.comp hu gg_polyRaw_firstFree

@[local fun_prop]
private theorem gg_polyRaw_used_comp {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {E : α → List (ℕ × ℕ)} {R : α → List ((ℕ × ℕ) × ℕ)} {e : α → ℕ × ℕ} (hE : PolyRaw E)
    (hR : PolyRaw R) (he : PolyRaw e) : PolyRaw fun a => gg_used (E a) (R a) (e a) := by
  unfold gg_used
  fun_prop

private theorem gg_polyRaw_step :
    PolyRaw (fun p : (List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => gg_step p.1 p.2) := by
  unfold gg_step
  fun_prop

private theorem gg_length_step (c : List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)) (e : ℕ × ℕ) :
    (bitEncode (gg_step c e)).length ≤
      (bitEncode c).length + 13 * (2 * (bitEncode e).length + 1) := by
  obtain ⟨E, R⟩ := c
  have hs : (gg_firstFree (gg_used E R e)).size ≤ 5 :=
    Nat.size_le.2 (lt_of_le_of_lt (gg_firstFree_le _) (by norm_num [numLabels]))
  simp only [gg_step, PolyRaw.encode_pair, PolyRaw.encode_append, PolyRaw.encode_cons,
    PolyRaw.encode_nil, List.length_append, length_delimit, List.length_nil,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  omega

private theorem gg_length_fold : ∀ (l : List (ℕ × ℕ)) (c : List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)),
    (bitEncode (l.foldl gg_step c)).length ≤ (bitEncode c).length + 13 * (bitEncode l).length := by
  intro l
  induction l with
  | nil => intro c; simp
  | cons e l ih =>
    intro c
    rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
    have h1 := ih (gg_step c e)
    have h2 := gg_length_step c e
    omega

private theorem gg_polyRaw_fold :
    PolyRaw (fun es : List (ℕ × ℕ) => (es.foldl gg_step (es, [])).2.map Prod.snd) := by
  have hfold := PolyRaw.foldl gg_polyRaw_step (Polynomial.C 13 * Polynomial.X) fun c l => by
    change (bitEncode (l.foldl gg_step c)).length ≤ _
    have h := gg_length_fold l c
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  obtain ⟨M, hM, hMd⟩ : ∃ M : List (ℕ × ℕ) → List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ),
      PolyRaw M ∧ ∀ es, M es = es.foldl gg_step (es, []) :=
    ⟨_, PolyRaw.comp (PolyRaw.pair (PolyRaw.pair PolyRaw.id (PolyRaw.const [])) PolyRaw.id)
      hfold, fun es => rfl⟩
  refine PolyRaw.congr (f := fun es => (M es).2.map Prod.snd) (by fun_prop) fun es => ?_
  rw [hMd]

end Poly

/-- The greedy labeling: the entries are processed in order, and the label of an entry is the
least label below `numLabels` that no earlier conflicting entry has, or `numLabels` if every label
below `numLabels` is taken. -/
private def greedy (edges : List (ℕ × ℕ)) : List ℕ :=
  ((edges.foldl (fun (acc : List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)) e =>
      (acc.1, acc.2 ++ [(e, ((List.range numLabels).filter fun l =>
        !decide (l ∈ (acc.2.filter fun p => conflict acc.1 p.1 e).map Prod.snd)).headD
          numLabels)]))
    (edges, [])).2).map Prod.snd

private theorem length_greedy (es : List (ℕ × ℕ)) : (greedy es).length = es.length := by
  obtain ⟨R, h1, -, h3⟩ := gg_spec es
  change ((es.foldl gg_step (es, [])).2.map Prod.snd).length = _
  rw [h3, List.length_map, ← h1, List.length_map]

private theorem greedy_ne (es : List (ℕ × ℕ)) {i j : ℕ} (hi : i < es.length) (hj : j < es.length)
    (hij : i ≠ j) (hc : conflict es (es.getD i (0, 0)) (es.getD j (0, 0)) = true)
    (hli : (greedy es).getD i numLabels < numLabels)
    (hlj : (greedy es).getD j numLabels < numLabels) :
    (greedy es).getD i numLabels ≠ (greedy es).getD j numLabels := by
  obtain ⟨R, h1, h2, h3⟩ := gg_spec es
  have hlen : R.length = es.length := by rw [← h1, List.length_map]
  have hg : ∀ k (hk : k < es.length), (greedy es).getD k numLabels = R[k].2 := by
    intro k hk
    change ((es.foldl gg_step (es, [])).2.map Prod.snd).getD k numLabels = _
    simp [h3, List.getD_eq_getElem?_getD, hlen, hk]
  have he : ∀ k (hk : k < es.length), es.getD k (0, 0) = R[k].1 := by
    intro k hk
    have hk' : k < R.length := by omega
    subst h1
    simp [List.getD_eq_getElem?_getD, hk']
  rw [hg i hi] at hli
  rw [hg j hj] at hlj
  rw [hg i hi, hg j hj]
  rw [he i hi, he j hj] at hc
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact gg_lt_ne es R h2 h (by omega) hc hlj
  · exact (gg_lt_ne es R h2 h (by omega) (by rwa [gg_conflict_comm]) hli).symm

private theorem greedy_lt (es : List (ℕ × ℕ)) (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hdeg : ∀ x, (es.filter fun e => e.1 = x ∨ e.2 = x).length ≤ 3) :
    ∀ l ∈ greedy es, l < numLabels := by
  intro l hl
  obtain ⟨R, h1, h2, h3⟩ := gg_spec es
  change l ∈ (es.foldl gg_step (es, [])).2.map Prod.snd at hl
  rw [h3, List.mem_map] at hl
  obtain ⟨p, hp, rfl⟩ := hl
  exact gg_good_lt es R h1 h2 hloop hdeg p hp

open Cslib.Complexity.PolynomialEncoding in
private theorem polyRaw_greedy : PolyRaw greedy := gg_polyRaw_fold

end Greedy

section Core

/-- Layer 0 of the core: edges `(u, v, page)`. -/
private def layer0 : List (ℕ × ℕ × Bool) := [
  (0, 7, true), (0, 8, false), (0, 19, true), (0, 28, false), (0, 37, false),
  (1, 5, false), (1, 6, false), (1, 8, false), (1, 15, true), (1, 16, false),
  (1, 18, false), (1, 20, true), (1, 21, false), (1, 27, true), (1, 39, false),
  (2, 3, true), (2, 7, true), (2, 9, true), (2, 10, false), (2, 11, false),
  (2, 12, true), (2, 13, true), (2, 14, true), (2, 15, false), (2, 16, true),
  (2, 17, true), (2, 18, false), (2, 19, true), (2, 23, true), (2, 25, false),
  (2, 26, true), (2, 32, true), (2, 33, true), (2, 34, true), (2, 36, false),
  (3, 4, false), (3, 9, true), (3, 13, false), (3, 17, false), (3, 30, false),
  (3, 34, false), (4, 12, true), (4, 13, false), (4, 14, false), (4, 17, false),
  (4, 22, false), (4, 38, false), (5, 6, true), (5, 11, true), (5, 18, false),
  (5, 29, false), (5, 39, false), (6, 8, false), (6, 11, true), (6, 19, false),
  (6, 35, false), (6, 39, false), (7, 8, false), (7, 12, false), (7, 16, false),
  (7, 19, true), (7, 28, true), (7, 33, false), (8, 16, false), (8, 19, false),
  (8, 28, false), (8, 37, false), (9, 17, false), (9, 30, false), (9, 32, false),
  (10, 11, false), (10, 19, true), (10, 31, false), (10, 36, false), (11, 18, false),
  (11, 19, true), (11, 29, false), (11, 31, false), (11, 35, true), (12, 13, true),
  (12, 14, false), (12, 16, false), (12, 22, true), (12, 33, false), (12, 38, false),
  (13, 22, false), (13, 34, false), (14, 16, false), (14, 17, false), (14, 23, false),
  (14, 26, false), (14, 38, false), (15, 16, true), (15, 18, false), (15, 20, true),
  (15, 24, true), (15, 25, false), (15, 27, false), (16, 20, false), (16, 21, false),
  (16, 23, false), (16, 24, false), (16, 25, true), (17, 26, false), (17, 30, false),
  (17, 32, false), (18, 27, false), (18, 29, false), (19, 31, true), (19, 35, false),
  (19, 36, true), (19, 37, false), (20, 21, false), (20, 24, false)]


/-- Layer 1 of the core: edges `(u, v, page)`. -/
private def layer1 : List (ℕ × ℕ × Bool) := [
  (0, 1, false), (0, 2, false), (0, 4, false), (0, 5, true), (0, 9, false),
  (0, 11, false), (0, 16, false), (0, 17, false), (0, 30, false), (0, 32, false),
  (0, 34, false), (1, 2, true), (1, 4, true), (1, 7, false), (1, 17, false),
  (1, 28, true), (1, 29, false), (1, 30, false), (1, 35, false), (2, 4, false),
  (2, 28, false), (2, 30, false), (3, 6, true), (3, 7, true), (3, 8, true),
  (3, 11, true), (3, 14, true), (3, 15, true), (3, 16, true), (3, 18, false),
  (3, 23, false), (3, 31, true), (3, 33, false), (3, 36, true), (3, 39, true),
  (4, 5, true), (4, 7, true), (4, 15, true), (4, 21, true), (4, 28, false),
  (4, 29, true), (5, 9, true), (5, 15, false), (5, 21, false), (5, 34, true),
  (5, 38, false), (6, 13, false), (6, 16, false), (6, 18, false), (6, 31, false),
  (6, 33, false), (7, 15, true), (7, 17, true), (7, 18, true), (7, 23, true),
  (7, 29, false), (7, 35, false), (8, 9, false), (8, 14, true), (8, 15, false),
  (8, 22, false), (8, 39, false), (9, 11, false), (9, 14, false), (9, 15, false),
  (9, 22, false), (9, 34, false), (9, 38, false), (10, 13, false), (10, 16, false),
  (10, 17, false), (10, 20, true), (10, 37, false), (11, 14, false), (11, 16, true),
  (11, 32, false), (11, 36, false), (12, 17, true), (12, 18, false), (12, 19, false),
  (12, 20, true), (12, 24, false), (12, 25, false), (12, 27, false), (13, 16, false),
  (13, 18, false), (13, 20, true), (13, 26, false), (13, 37, false), (14, 22, false),
  (14, 36, false), (15, 21, false), (15, 38, false), (15, 39, false), (16, 17, false),
  (16, 31, false), (16, 32, false), (17, 18, true), (17, 19, true), (17, 20, true),
  (17, 27, true), (17, 35, false), (18, 19, true), (18, 20, false), (18, 23, false),
  (18, 24, false), (18, 25, false), (18, 26, false), (18, 33, false), (19, 24, false),
  (19, 27, false), (20, 25, false), (20, 26, false), (20, 37, true)]


/-- Layer 2 of the core: edges `(u, v, page)`. -/
private def layer2 : List (ℕ × ℕ × Bool) := [
  (0, 3, false), (0, 10, true), (0, 12, false), (0, 14, false), (0, 15, false),
  (0, 29, false), (0, 35, false), (1, 3, false), (1, 11, false), (1, 12, false),
  (1, 13, true), (1, 19, false), (1, 23, false), (1, 26, false), (1, 33, false),
  (2, 5, true), (2, 8, false), (2, 20, true), (2, 31, false), (2, 38, false),
  (3, 5, false), (3, 10, true), (3, 12, false), (3, 19, false), (3, 22, false),
  (3, 32, false), (3, 35, false), (4, 6, true), (4, 8, false), (4, 9, false),
  (4, 16, false), (4, 18, false), (4, 20, false), (4, 30, false), (4, 36, false),
  (4, 37, false), (4, 39, false), (5, 8, true), (5, 10, true), (5, 14, true),
  (5, 19, true), (5, 20, true), (5, 22, false), (5, 27, true), (5, 31, true),
  (5, 32, false), (6, 7, false), (6, 9, true), (6, 10, false), (6, 14, false),
  (6, 20, false), (6, 36, false), (6, 37, true), (7, 9, true), (7, 10, false),
  (7, 24, false), (8, 10, true), (8, 18, false), (8, 20, false), (8, 21, false),
  (8, 31, false), (8, 38, false), (9, 10, true), (9, 16, true), (9, 18, true),
  (9, 24, true), (9, 37, false), (9, 39, false), (10, 14, false), (10, 18, true),
  (10, 21, true), (10, 24, false), (10, 29, false), (10, 32, true), (10, 35, true),
  (11, 12, true), (11, 13, false), (11, 15, true), (11, 17, false), (11, 23, false),
  (11, 25, false), (11, 26, false), (11, 28, false), (11, 34, true), (12, 15, false),
  (12, 26, false), (12, 34, false), (13, 15, true), (13, 17, true), (13, 19, true),
  (13, 23, false), (13, 25, false), (13, 33, true), (14, 15, false), (14, 19, true),
  (14, 20, false), (14, 27, false), (14, 29, false), (15, 17, true), (15, 19, true),
  (15, 28, true), (15, 34, false), (16, 18, true), (16, 30, false), (16, 39, false),
  (17, 25, false), (17, 28, false), (18, 21, false), (18, 30, false), (19, 22, false),
  (19, 33, false), (20, 27, false), (20, 36, false), (20, 38, false)]


/-- Spine positions of the core vertices in each layer. -/
private def corePos : Fin 3 → List ℕ
  | 0 => [
      16, 40, 4, 28, 24, 10, 12, 20, 18, 30, 6, 8, 22, 26,
      34, 2, 36, 32, 0, 14, 38, 39, 25, 35, 37, 3, 33, 1,
      17, 9, 29, 7, 31, 21, 27, 13, 5, 15, 23, 11]
  | 1 => [
      30, 36, 34, 12, 32, 26, 14, 38, 22, 28, 0, 18, 6, 2,
      20, 24, 16, 40, 10, 8, 4, 25, 21, 11, 9, 5, 3, 7,
      33, 37, 35, 15, 17, 13, 29, 39, 19, 1, 27, 23]
  | 2 => [
      4, 12, 28, 6, 38, 8, 40, 0, 30, 36, 2, 18, 20, 14,
      24, 22, 34, 16, 32, 10, 26, 31, 9, 13, 1, 15, 19, 25,
      17, 3, 33, 29, 7, 11, 21, 5, 39, 37, 27, 35]

/-- The core edge list. -/
private def coreEdges : List (ℕ × ℕ) := (layer0 ++ layer1 ++ layer2).map fun e => (e.1, e.2.1)

/-- The layers as a function. -/
private def layerE : Fin 3 → List (ℕ × ℕ × Bool)
  | 0 => layer0
  | 1 => layer1
  | 2 => layer2

/-- The positions as a function. -/
private def posL (c : Fin 3) : List ℕ := corePos c

private theorem coreEdges_length : coreEdges.length = 342 := by decide +kernel

private theorem layer_length (c : Fin 3) : (layerE c).length = 114 := by
  fin_cases c <;> decide +kernel

private theorem coreEdges_nodup : coreEdges.Nodup := by decide +kernel

private theorem coreEdges_lt : ∀ e ∈ coreEdges, e.1 < e.2 ∧ e.2 < 40 ∧ e.1 < 21 := by decide +kernel

private theorem layer_chk (c : Fin 3) : ∀ e ∈ layerE c, ∀ e' ∈ layerE c, e.2.2 = e'.2.2 →
    crossesB ((posL c).getD e.1 0) ((posL c).getD e.2.1 0) ((posL c).getD e'.1 0)
      ((posL c).getD e'.2.1 0) = false := by
  fin_cases c <;> decide +kernel

private theorem pos_inj (c : Fin 3) : ∀ x < 40, ∀ y < 40, (posL c).getD x 0 = (posL c).getD y 0 →
    x = y := by
  fin_cases c <;> decide +kernel

end Core

section Glue

open MetaMathlibExt.Complexity.NPComplete

/-- W-vertex of a label. -/
private def wv (l : ℕ) : ℕ := 21 + l

/-- The cubic graph's edges, shifted past the core. -/
private def shiftE (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.map fun e => (40 + e.1, 40 + e.2)

/-- The W-edges: both ends of each edge are joined to the W-vertex of its label. -/
private def wEdges (es : List (ℕ × ℕ)) (lab : List ℕ) : List (ℕ × ℕ) :=
  (es.zip lab).flatMap fun p => [(40 + p.1.1, wv p.2), (40 + p.1.2, wv p.2)]

/-- The output edge list. -/
private def outEdges (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coreEdges ++ shiftE es ++ wEdges es (greedy es)

/-- The reduction applies only when `2|E| = 3n` and all labels are below `numLabels`. -/
private def okB (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  decide (2 * es.length = 3 * n) && (greedy es).all fun l => decide (l < numLabels)

/-- The instance map. -/
private def redInst (i : ℕ × List (ℕ × ℕ)) : GraphThickness.GraphThicknessInstance :=
  if okB i.1 i.2 then (40 + i.1, outEdges i.2, 3) else (0, [], 0)

/-- The simple-graph part of well-formedness. -/
private def SimpleE (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  List.Nodup es ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

/-- The label of an entry. -/
private def labOf (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ := (greedy es).getD (es.idxOf e) numLabels

private theorem okB_lt {n : ℕ} {es : List (ℕ × ℕ)} (h : okB n es = true) :
    ∀ l ∈ greedy es, l < numLabels := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.2

private theorem okB_eq {n : ℕ} {es : List (ℕ × ℕ)} (h : okB n es = true) :
    2 * es.length = 3 * n := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem labOf_lt {n : ℕ} {es : List (ℕ × ℕ)} (h : okB n es = true) {e : ℕ × ℕ}
    (he : e ∈ es) : labOf es e < numLabels := by
  have hi : es.idxOf e < (greedy es).length := by
    rw [length_greedy]; exact List.idxOf_lt_length_iff.mpr he
  unfold labOf
  rw [List.getD_eq_getElem _ _ hi]
  exact okB_lt h _ (List.getElem_mem hi)

private theorem labOf_ne {n : ℕ} {es : List (ℕ × ℕ)} (h : okB n es = true)
    {e e' : ℕ × ℕ} (he : e ∈ es) (he' : e' ∈ es) (hne : e ≠ e')
    (hc : conflict es e e' = true) : labOf es e ≠ labOf es e' := by
  have hi := List.idxOf_lt_length_iff.mpr he
  have hj := List.idxOf_lt_length_iff.mpr he'
  have hij : es.idxOf e ≠ es.idxOf e' := fun hh =>
    hne (by rw [← List.getElem_idxOf hi, ← List.getElem_idxOf hj]; simp only [hh])
  refine greedy_ne es hi hj hij ?_ (labOf_lt h he) (labOf_lt h he')
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_idxOf,
    List.getElem_idxOf]

open MetaMathlibExt.Complexity.NPComplete

private theorem mem_shiftE {es : List (ℕ × ℕ)} {t : ℕ × ℕ} :
    t ∈ shiftE es ↔ ∃ e ∈ es, t = (40 + e.1, 40 + e.2) := by
  simp only [shiftE, List.mem_map]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩

private theorem mem_wEdges {es : List (ℕ × ℕ)} {lab : List ℕ} {t : ℕ × ℕ} :
    t ∈ wEdges es lab ↔ ∃ p ∈ es.zip lab, t = (40 + p.1.1, wv p.2) ∨ t = (40 + p.1.2, wv p.2) := by
  simp only [wEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem mem_zip_greedy (es : List (ℕ × ℕ)) {e : ℕ × ℕ} (he : e ∈ es) :
    (e, labOf es e) ∈ es.zip (greedy es) := by
  have hi := List.idxOf_lt_length_iff.mpr he
  have hi' : es.idxOf e < (greedy es).length := by rw [length_greedy]; exact hi
  rw [List.mem_iff_getElem]
  refine ⟨es.idxOf e, by simp [hi, hi'], ?_⟩
  rw [List.getElem_zip]
  simp [labOf, List.getElem_idxOf hi, List.getElem?_eq_getElem hi']

private theorem eq_of_mem_zip_greedy {es : List (ℕ × ℕ)} (hnd : es.Nodup) {p : (ℕ × ℕ) × ℕ}
    (hp : p ∈ es.zip (greedy es)) : p.1 ∈ es ∧ p.2 = labOf es p.1 := by
  rw [List.mem_iff_getElem] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  have hk1 : k < es.length := by simp at hk; omega
  have hk2 : k < (greedy es).length := by rw [length_greedy]; exact hk1
  rw [List.getElem_zip]
  refine ⟨List.getElem_mem hk1, ?_⟩
  simp only [labOf]
  rw [hnd.idxOf_getElem, List.getD_eq_getElem _ _ hk2]

private theorem mem_wEdges_greedy {es : List (ℕ × ℕ)} (hnd : es.Nodup) {t : ℕ × ℕ} :
    t ∈ wEdges es (greedy es) ↔ ∃ e ∈ es,
      t = (40 + e.1, wv (labOf es e)) ∨ t = (40 + e.2, wv (labOf es e)) := by
  rw [mem_wEdges]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨h1, h2⟩ := eq_of_mem_zip_greedy hnd hp
    exact ⟨p.1, h1, by rwa [← h2]⟩
  · rintro ⟨e, he, h⟩
    exact ⟨_, mem_zip_greedy es he, h⟩

private theorem fst_of_mem_wEdges {es : List (ℕ × ℕ)} {lab : List ℕ} {t : ℕ × ℕ}
    (h : t ∈ wEdges es lab) (hl : ∀ l ∈ lab, l < numLabels) :
    40 ≤ t.1 ∧ t.2 < 40 ∧ 21 ≤ t.2 ∧ ∃ e ∈ es, t.1 = 40 + e.1 ∨ t.1 = 40 + e.2 := by
  rw [mem_wEdges] at h
  obtain ⟨p, hp, h⟩ := h
  have h1 := (List.of_mem_zip hp).1
  have h2 := hl _ (List.of_mem_zip hp).2
  simp only [numLabels] at h2
  rcases h with rfl | rfl <;> simp only [wv] <;>
    exact ⟨by omega, by omega, by omega, p.1, h1, by simp⟩

private theorem wEdges_nodup {n : ℕ} {es : List (ℕ × ℕ)} (hok : okB n es = true)
    (hs : SimpleE n es) : (wEdges es (greedy es)).Nodup := by
  obtain ⟨hnd, hes⟩ := hs
  unfold wEdges
  rw [List.nodup_flatMap]
  constructor
  · intro p hp
    have h1 := (List.of_mem_zip hp).1
    simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    have := (hes _ h1).2.2.1
    omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi1 : i < es.length := by simp at hi; omega
    have hj1 : j < es.length := by simp at hj; omega
    simp only [List.getElem_zip]
    have hne : es[i] ≠ es[j] := fun h => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp h)
    have hli := eq_of_mem_zip_greedy hnd (p := (es[i], (greedy es)[i]'(by
      rw [length_greedy]; exact hi1))) (by rw [List.mem_iff_getElem]; exact ⟨i, hi, by simp⟩)
    have hlj := eq_of_mem_zip_greedy hnd (p := (es[j], (greedy es)[j]'(by
      rw [length_greedy]; exact hj1))) (by rw [List.mem_iff_getElem]; exact ⟨j, hj, by simp⟩)
    simp only at hli hlj
    rw [hli.2, hlj.2]
    have key : ∀ x y : ℕ, (x = es[i].1 ∨ x = es[i].2) → (y = es[j].1 ∨ y = es[j].2) →
        (40 + x, wv (labOf es es[i])) ≠ (40 + y, wv (labOf es es[j])) := by
      intro x y hx hy heq
      simp only [Prod.mk.injEq, wv] at heq
      have hxy : x = y := by omega
      have hl : labOf es es[i] = labOf es es[j] := by omega
      refine labOf_ne hok (List.getElem_mem hi1) (List.getElem_mem hj1) hne ?_ hl
      subst hxy
      simp only [conflict, near, Bool.or_eq_true, beq_iff_eq]
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp [h]
    simp only [Function.onFun]
    rw [List.disjoint_iff_ne]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) b (rfl | rfl) <;> apply key <;> simp

open MetaMathlibExt.Complexity.NPComplete

private theorem mem_outEdges {es : List (ℕ × ℕ)} {t : ℕ × ℕ} :
    t ∈ outEdges es ↔ t ∈ coreEdges ∨ t ∈ shiftE es ∨ t ∈ wEdges es (greedy es) := by
  simp only [outEdges, List.mem_append, or_assoc]

/-- Coordinates of an output entry. -/
private theorem classify {n : ℕ} {es : List (ℕ × ℕ)} (hok : okB n es = true) {t : ℕ × ℕ}
    (ht : t ∈ outEdges es) :
    (t.1 < t.2 ∧ t.2 < 40 ∧ t.1 < 21) ∨ (∃ e ∈ es, t = (40 + e.1, 40 + e.2)) ∨
      (40 ≤ t.1 ∧ t.2 < 40 ∧ 21 ≤ t.2 ∧ ∃ e ∈ es, t.1 = 40 + e.1 ∨ t.1 = 40 + e.2) := by
  rcases mem_outEdges.mp ht with h | h | h
  · exact .inl (coreEdges_lt t h)
  · exact .inr (.inl (mem_shiftE.mp h))
  · exact .inr (.inr (fst_of_mem_wEdges h (okB_lt hok)))

private theorem wf_out {n : ℕ} {es : List (ℕ × ℕ)} (hok : okB n es = true) :
    GraphThickness.WellFormed (40 + n, outEdges es, 3) ↔ SimpleE n es := by
  constructor
  · rintro ⟨⟨hnd, hall⟩, -⟩
    have hB : (shiftE es).Nodup := by
      have := List.nodup_append.mp hnd
      exact (List.nodup_append.mp this.1).2.1
    have hes : es.Nodup := by
      exact List.Nodup.of_map (fun e : ℕ × ℕ => (40 + e.1, 40 + e.2)) hB
    refine ⟨hes, fun e he => ?_⟩
    have hm : (40 + e.1, 40 + e.2) ∈ outEdges es :=
      mem_outEdges.mpr (.inr (.inl (mem_shiftE.mpr ⟨e, he, rfl⟩)))
    obtain ⟨h1, h2, h3, h4⟩ := hall _ hm
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun hr => h4 ?_⟩
    exact mem_outEdges.mpr (.inr (.inl (mem_shiftE.mpr ⟨_, hr, rfl⟩)))
  · intro hs
    obtain ⟨hnd, hes⟩ := hs
    refine ⟨⟨?_, fun t ht => ?_⟩, by norm_num⟩
    · have hinj : Function.Injective fun e : ℕ × ℕ => (40 + e.1, 40 + e.2) := by
        intro a b h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)
      have hB : (shiftE es).Nodup := hnd.map hinj
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨coreEdges_nodup, hB, ?_⟩,
        wEdges_nodup hok ⟨hnd, hes⟩, ?_⟩
      · intro a ha b hb hab
        subst hab
        have := (coreEdges_lt a ha).2.2
        obtain ⟨e, -, rfl⟩ := mem_shiftE.mp hb
        simp only at this
        omega
      · intro a ha b hb hab
        subst hab
        have hw := fst_of_mem_wEdges hb (okB_lt hok)
        rcases List.mem_append.mp ha with h | h
        · have := (coreEdges_lt a h).2.2
          omega
        · obtain ⟨e, -, rfl⟩ := mem_shiftE.mp h
          simp at hw
    · rcases classify hok ht with ⟨h1, h2, -⟩ | ⟨e, he, rfl⟩ | ⟨h1, h2, h3, e, he, h4⟩
      · refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
        rcases classify hok hr with ⟨h5, -, -⟩ | ⟨f, -, hf⟩ | ⟨h5, -, -⟩
        · simp at h5; omega
        · simp only [Prod.mk.injEq] at hf; omega
        · simp at h5; omega
      · obtain ⟨h1, h2, h3, h4⟩ := hes e he
        refine ⟨by simp; omega, by simp; omega, by simp; omega, fun hr => ?_⟩
        rcases classify hok hr with ⟨-, h5, -⟩ | ⟨f, hf, hf'⟩ | ⟨-, h5, -⟩
        · simp at h5
        · simp only [Prod.mk.injEq] at hf'
          exact h4 (by rw [show e.2 = f.1 by omega, show e.1 = f.2 by omega]; exact hf)
        · simp at h5
      · obtain ⟨h5, h6, -, -⟩ := hes e he
        refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
        rcases classify hok hr with ⟨-, h7, -⟩ | ⟨f, -, hf⟩ | ⟨h7, -, -⟩
        · simp at h7; omega
        · simp only [Prod.mk.injEq] at hf; omega
        · simp at h7; omega

open MetaMathlibExt.Complexity.NPComplete

/-- Number of entries containing `x`. -/
private def listDeg (es : List (ℕ × ℕ)) (x : ℕ) : ℕ := (es.filter fun e => e.1 = x ∨ e.2 = x).length

private theorem listDeg_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (x : ℕ) :
    listDeg (e :: es) x = listDeg es x + if e.1 = x ∨ e.2 = x then 1 else 0 := by
  unfold listDeg
  by_cases h : e.1 = x ∨ e.2 = x <;> simp [h]

private theorem sum_listDeg {n : ℕ} (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∑ x ∈ Finset.range n, listDeg es x = 2 * es.length := by
  induction es with
  | nil => simp [listDeg]
  | cons e es ih =>
    simp only [listDeg_cons, Finset.sum_add_distrib, List.length_cons]
    rw [ih fun f hf => h f (List.mem_cons_of_mem _ hf)]
    obtain ⟨h1, h2, h3⟩ := h e (List.mem_cons_self ..)
    have : ∑ x ∈ Finset.range n, (if e.1 = x ∨ e.2 = x then 1 else 0) = 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_one]
      have : (Finset.range n).filter (fun x => e.1 = x ∨ e.2 = x) = {e.1, e.2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨-, h | h⟩ <;> simp [h]
        · rintro (rfl | rfl) <;> simp [h1, h2]
      rw [this, Finset.card_pair h3]
    omega

private theorem listDeg_eq_zero {n : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {x : ℕ} (hx : n ≤ x) : listDeg es x = 0 := by
  unfold listDeg
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  have := h e he
  simp only [decide_eq_true_eq, not_or]
  omega

open Classical in
private theorem degree_eq_listDeg {n : ℕ} {es : List (ℕ × ℕ)} (hs : SimpleE n es) (u : Fin n) :
    (CubicChromaticIndex.Graph (n, es)).degree u = listDeg es u := by
  obtain ⟨hnd, hes⟩ := hs
  let other (e : ℕ × ℕ) : ℕ := if e.1 = (u : ℕ) then e.2 else e.1
  let L := es.filter fun e => e.1 = (u : ℕ) ∨ e.2 = (u : ℕ)
  have hinj : ∀ e ∈ L, ∀ e' ∈ L, other e = other e' → e = e' := by
    intro e he e' he' h
    simp only [L, List.mem_filter, decide_eq_true_eq] at he he'
    obtain ⟨he, hu⟩ := he
    obtain ⟨he', hu'⟩ := he'
    have h1 := (hes e he).2.2.2
    have h2 := (hes e' he').2.2.2
    simp only [other] at h
    by_cases a1 : e.1 = (u : ℕ) <;> by_cases a2 : e'.1 = (u : ℕ) <;>
      simp only [a1, a2, ↓reduceIte] at h
    · exact Prod.ext (by omega) h
    · have b2 : e'.2 = (u : ℕ) := hu'.resolve_left a2
      exact absurd (show (e.2, e.1) ∈ es by
        rw [show (e.2, e.1) = e' from Prod.ext (by omega) (by omega)]; exact he') h1
    · have b1 : e.2 = (u : ℕ) := hu.resolve_left a1
      exact absurd (show (e'.2, e'.1) ∈ es by
        rw [show (e'.2, e'.1) = e from Prod.ext (by omega) (by omega)]; exact he) h2
    · exact Prod.ext h (by omega)
  have hL : (L.map other).Nodup := (hnd.filter _).map_on hinj
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have key : ((CubicChromaticIndex.Graph (n, es)).neighborFinset u).map
      ⟨Fin.val, Fin.val_injective⟩ = (L.map other).toFinset := by
    ext v
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [CubicChromaticIndex.Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj] at hw
      obtain ⟨hne, h | h⟩ := hw
      · refine ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, ?_⟩
        simp [other]
      · refine ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, ?_⟩
        have : ((w : ℕ)) ≠ u := fun h' => hne (Fin.ext h'.symm)
        simp [other, this]
    · rintro ⟨e, he, rfl⟩
      simp only [L, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨he, hu⟩ := he
      obtain ⟨h1, h2, h3, -⟩ := hes e he
      by_cases h : e.1 = u
      · refine ⟨⟨e.2, h2⟩, ?_, by simp [other, h]⟩
        simp only [CubicChromaticIndex.Graph, Cslib.Complexity.Karp.edgeGraph,
          SimpleGraph.fromRel_adj]
        refine ⟨fun h' => h3 (by rw [h]; exact congrArg Fin.val h'), .inl ?_⟩
        rw [← h]; exact he
      · have hu2 : e.2 = u := hu.resolve_left h
        refine ⟨⟨e.1, h1⟩, ?_, by simp [other, h]⟩
        simp only [CubicChromaticIndex.Graph, Cslib.Complexity.Karp.edgeGraph,
          SimpleGraph.fromRel_adj]
        refine ⟨fun h' => h3 (by rw [hu2]; exact (congrArg Fin.val h').symm), .inr ?_⟩
        rw [← hu2]; exact he
  have := congrArg Finset.card key
  rw [Finset.card_map, List.toFinset_card_of_nodup hL, List.length_map] at this
  exact this

open Classical in
private theorem listDeg_le_of_cubic {n : ℕ} {es : List (ℕ × ℕ)} (hs : SimpleE n es)
    (hc : (CubicChromaticIndex.Graph (n, es)).IsRegularOfDegree 3) :
    ∀ x, listDeg es x = if x < n then 3 else 0 := by
  intro x
  split_ifs with hx
  · rw [← degree_eq_listDeg hs ⟨x, hx⟩]
    exact hc _
  · exact listDeg_eq_zero (fun e he => ⟨(hs.2 e he).1, (hs.2 e he).2.1⟩) (by omega)

open Classical in
private theorem two_mul_length_of_cubic {n : ℕ} {es : List (ℕ × ℕ)} (hs : SimpleE n es)
    (hc : (CubicChromaticIndex.Graph (n, es)).IsRegularOfDegree 3) :
    2 * es.length = 3 * n := by
  rw [← sum_listDeg es (fun e he => ⟨(hs.2 e he).1, (hs.2 e he).2.1, (hs.2 e he).2.2.1⟩)]
  rw [Finset.sum_congr rfl fun x hx => by
    rw [listDeg_le_of_cubic hs hc x,
      ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mp hx) h]]
  simp [mul_comm]

open Classical in
private theorem cubic_of_le {n : ℕ} {es : List (ℕ × ℕ)} (hs : SimpleE n es)
    (hle : ∀ x, listDeg es x ≤ 3) (h2 : 2 * es.length = 3 * n) :
    (CubicChromaticIndex.Graph (n, es)).IsRegularOfDegree 3 := by
  intro u
  rw [degree_eq_listDeg hs u]
  have hsum := sum_listDeg es (fun e he =>
    ⟨(hs.2 e he).1, (hs.2 e he).2.1, (hs.2 e he).2.2.1⟩)
  by_contra hne
  have hlt : listDeg es u < 3 := lt_of_le_of_ne (hle u) hne
  have : ∑ x ∈ Finset.range n, listDeg es x < ∑ x ∈ Finset.range n, 3 :=
    Finset.sum_lt_sum (fun x _ => hle x) ⟨u, Finset.mem_range.mpr u.isLt, hlt⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

private theorem okB_of_wf {n : ℕ} {es : List (ℕ × ℕ)} (h : CubicChromaticIndex.WellFormed (n, es)) :
    okB n es = true := by
  obtain ⟨hs, hc⟩ := h
  have hs' : SimpleE n es := hs
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨two_mul_length_of_cubic hs' hc, greedy_lt es (fun e he => (hs'.2 e he).2.2.1)
    fun x => ?_⟩
  change listDeg es x ≤ 3
  rw [listDeg_le_of_cubic hs' hc x]
  split_ifs <;> omega

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

/-- The layer of an entry under an assignment of positions to layers. -/
private def colOf (O : List (ℕ × ℕ)) (f : Fin O.length → Fin 3) (t : ℕ × ℕ) : Fin 3 :=
  if h : t ∈ O then f ⟨O.idxOf t, List.idxOf_lt_length_iff.mpr h⟩ else 0

private theorem mem_edgeClass {N : ℕ} {O : List (ℕ × ℕ)} (hnd : O.Nodup) (f : Fin O.length → Fin 3)
    (c : Fin 3) {t : ℕ × ℕ} :
    t ∈ GraphThickness.edgeClass (N, O, 3) f c ↔ t ∈ O ∧ colOf O f t = c := by
  simp only [GraphThickness.edgeClass, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨List.get_mem _ _, ?_⟩
    have hm : O.get j ∈ O := List.get_mem _ _
    have hidx : (⟨O.idxOf (O.get j), List.idxOf_lt_length_iff.mpr hm⟩ : Fin O.length) = j :=
      Fin.ext (by simpa using hnd.idxOf_getElem j j.isLt)
    simp only [colOf, hm, dite_true, hidx, hj]
  · rintro ⟨hm, hc⟩
    refine ⟨⟨O.idxOf t, List.idxOf_lt_length_iff.mpr hm⟩, ?_, ?_⟩
    · simpa [colOf, hm] using hc
    · simp [List.getElem_idxOf]

private theorem layer_adj {N : ℕ} {O : List (ℕ × ℕ)} (hnd : O.Nodup) (f : Fin O.length → Fin 3)
    (c : Fin 3) {x y : Fin N} :
    (edgeGraph N (GraphThickness.edgeClass (N, O, 3) f c)).Adj x y ↔ x ≠ y ∧
      ((((x : ℕ), (y : ℕ)) ∈ O ∧ colOf O f ((x : ℕ), (y : ℕ)) = c) ∨
        (((y : ℕ), (x : ℕ)) ∈ O ∧ colOf O f ((y : ℕ), (x : ℕ)) = c)) := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_edgeClass hnd]

private theorem sum_filter_fin3 {α : Type} (l : List α) (g : α → Fin 3) :
    (l.filter fun t => g t = 0).length + (l.filter fun t => g t = 1).length +
      (l.filter fun t => g t = 2).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    have : g a = 0 ∨ g a = 1 ∨ g a = 2 := by
      rcases g a with ⟨_ | _ | _ | k, hk⟩
      · simp
      · simp
      · simp
      · omega
    rcases this with h | h | h <;> simp [h] <;> omega

section Sound

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The core vertices. -/
private def coreU (n : ℕ) : Finset (Fin (40 + n)) := Finset.univ.filter fun v => (v : ℕ) < 40

private theorem card_coreU (n : ℕ) : (coreU n).card = 40 := by
  rw [coreU, Fin.card_filter_val_lt]
  omega

open Classical in
private theorem induce_edges_le {G : SimpleGraph (Fin (40 + n))} (hG : G.IsPlanar) :
    (G.induce (coreU n : Set (Fin (40 + n)))).edgeSet.ncard ≤ 114 := by
  have hp : (G.induce (coreU n : Set (Fin (40 + n)))).IsPlanar :=
    MetaMathlibExt.FiveColor.planar_of_injective_hom hG
      (SimpleGraph.Embedding.induce _).toHom Subtype.val_injective
  have hc : Fintype.card (coreU n : Set (Fin (40 + n))) = 40 := by simp [card_coreU]
  have h := (hp.degree_sum_bounds _ (by omega)).1
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hc] at h
  rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] at *
  omega

/-- A core vertex as a vertex of the output graph. -/
private def cv (n x : ℕ) : Fin (40 + n) := ⟨x % 40, by omega⟩

/-- A core vertex as a vertex of the core set. -/
private def cvU (n x : ℕ) : (coreU n : Set (Fin (40 + n))) :=
  ⟨cv n x, by simp [coreU, cv]; omega⟩

private theorem core_count_ge {O : List (ℕ × ℕ)} (hsub : ∀ t ∈ coreEdges, t ∈ O) (hnd : O.Nodup)
    (f : Fin O.length → Fin 3) (c : Fin 3) :
    (coreEdges.filter fun t => colOf O f t = c).length ≤
      ((edgeGraph (40 + n) (GraphThickness.edgeClass (40 + n, O, 3) f c)).induce
        (coreU n : Set (Fin (40 + n)))).edgeSet.ncard := by
  set S := (coreEdges.filter fun t => colOf O f t = c).toFinset
  have hS : S.card = (coreEdges.filter fun t => colOf O f t = c).length :=
    List.toFinset_card_of_nodup (coreEdges_nodup.filter _)
  have hmem : ∀ t ∈ S, t ∈ coreEdges ∧ colOf O f t = c := by
    intro t ht
    simpa [S] using ht
  let F : ℕ × ℕ → Sym2 (coreU n : Set (Fin (40 + n))) := fun t => s(cvU n t.1, cvU n t.2)
  have hinj : Set.InjOn F (S : Set (ℕ × ℕ)) := by
    intro t ht t' ht' h
    obtain ⟨h1, h2, -⟩ := coreEdges_lt t (hmem t ht).1
    obtain ⟨h3, h4, -⟩ := coreEdges_lt t' (hmem t' ht').1
    simp only [F, Sym2.eq_iff, cvU, cv, Subtype.mk.injEq, Fin.mk.injEq] at h
    rw [Nat.mod_eq_of_lt (by omega : t.1 < 40), Nat.mod_eq_of_lt (by omega : t.2 < 40),
      Nat.mod_eq_of_lt (by omega : t'.1 < 40), Nat.mod_eq_of_lt (by omega : t'.2 < 40)] at h
    rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Prod.ext h5 h6
    · omega
  have hsub' : F '' (S : Set (ℕ × ℕ)) ⊆ ((edgeGraph (40 + n)
      (GraphThickness.edgeClass (40 + n, O, 3) f c)).induce
        (coreU n : Set (Fin (40 + n)))).edgeSet := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hc, hcol⟩ := hmem t ht
    obtain ⟨h1, h2, -⟩ := coreEdges_lt t hc
    simp only [F, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    rw [layer_adj hnd]
    simp only [cvU, cv, Nat.mod_eq_of_lt (by omega : t.1 < 40),
      Nat.mod_eq_of_lt (by omega : t.2 < 40)]
    refine ⟨fun h => ?_, .inl ⟨hsub t hc, hcol⟩⟩
    simp only [Fin.mk.injEq] at h
    omega
  calc (coreEdges.filter fun t => colOf O f t = c).length = S.card := hS.symm
    _ = (F '' (S : Set (ℕ × ℕ))).ncard := by
      rw [hinj.ncard_image, Set.ncard_coe_finset]
    _ ≤ _ := Set.ncard_le_ncard hsub' (Set.toFinite _)

private theorem core_count {O : List (ℕ × ℕ)} (hsub : ∀ t ∈ coreEdges, t ∈ O) (hnd : O.Nodup)
    (f : Fin O.length → Fin 3)
    (hpl : ∀ c, (edgeGraph (40 + n) (GraphThickness.edgeClass (40 + n, O, 3) f c)).IsPlanar)
    (c : Fin 3) :
    3 * (coreU n).card - 6 ≤ ((edgeGraph (40 + n)
      (GraphThickness.edgeClass (40 + n, O, 3) f c)).induce
        (coreU n : Set (Fin (40 + n)))).edgeSet.ncard := by
  rw [card_coreU]
  have h0 := core_count_ge (n := n) hsub hnd f 0
  have h1 := core_count_ge (n := n) hsub hnd f 1
  have h2 := core_count_ge (n := n) hsub hnd f 2
  have k0 := induce_edges_le (hpl 0)
  have k1 := induce_edges_le (hpl 1)
  have k2 := induce_edges_le (hpl 2)
  have hsum := sum_filter_fin3 coreEdges (colOf O f)
  rw [coreEdges_length] at hsum
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

end Sound

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

section Sound

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The layer graph of `c`. -/
private abbrev layerG (n : ℕ) (es : List (ℕ × ℕ)) (f : Fin (outEdges es).length → Fin 3)
    (c : Fin 3) : SimpleGraph (Fin (40 + n)) :=
  edgeGraph (40 + n) (GraphThickness.edgeClass (40 + n, outEdges es, 3) f c)

private theorem core_sub_out (es : List (ℕ × ℕ)) : ∀ t ∈ coreEdges, t ∈ outEdges es :=
  fun _ ht => mem_outEdges.mpr (.inl ht)

private theorem not_adj_W {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hnd : (outEdges es).Nodup) (c : Fin 3) {a b : Fin (40 + n)} (ha : 21 ≤ (a : ℕ))
    (hb : 21 ≤ (b : ℕ)) (ha' : (a : ℕ) < 40) (hb' : (b : ℕ) < 40) :
    ¬ (layerG n es f c).Adj a b := by
  rw [layer_adj hnd]
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;>
  rcases classify hok h with ⟨-, -, h1⟩ | ⟨e, -, he⟩ | ⟨h1, -, -⟩ <;>
    simp only [Prod.mk.injEq] at * <;> omega

/-- Lemma X in the layer graphs: two distinct W-vertices are not joined through cubic-graph
vertices. -/
private theorem no_path {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hnd : (outEdges es).Nodup) (hpl : ∀ c, (layerG n es f c).IsPlanar) (c : Fin 3)
    {a b y : Fin (40 + n)} (ha : 21 ≤ (a : ℕ)) (hb : 21 ≤ (b : ℕ)) (ha' : (a : ℕ) < 40)
    (hb' : (b : ℕ) < 40) (hab : a ≠ b) (hay : (layerG n es f c).Adj a y)
    (q : (layerG n es f c).Walk y b) (hq : ∀ v ∈ q.support, v ≠ b → 40 ≤ (v : ℕ)) : False := by
  refine lemmaX (hpl c) (coreU n) (by rw [card_coreU]; omega)
    (core_count (core_sub_out es) hnd f hpl c) (by simpa [coreU] using ha')
    (by simpa [coreU] using hb') hab (not_adj_W hok hnd c ha hb ha' hb') hay q ?_
  intro v hv hvb
  have := hq v hv hvb
  simp [coreU]
  omega

private theorem mem_out_W {es : List (ℕ × ℕ)} (hnd : es.Nodup) {e : ℕ × ℕ} (he : e ∈ es) {u : ℕ}
    (hu : u = e.1 ∨ u = e.2) : (40 + u, wv (labOf es e)) ∈ outEdges es := by
  refine mem_outEdges.mpr (.inr (.inr ((mem_wEdges_greedy hnd).mpr ⟨e, he, ?_⟩)))
  rcases hu with rfl | rfl <;> simp

private theorem mem_out_G {es : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ es) :
    (40 + e.1, 40 + e.2) ∈ outEdges es :=
  mem_outEdges.mpr (.inr (.inl (mem_shiftE.mpr ⟨e, he, rfl⟩)))

private theorem claimA {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hs : SimpleE n es) (hnd : (outEdges es).Nodup) (hpl : ∀ c, (layerG n es f c).IsPlanar)
    {e e' : ℕ × ℕ} (he : e ∈ es) (he' : e' ∈ es) (hne : e ≠ e') {u : ℕ}
    (hu : u = e.1 ∨ u = e.2) (hu' : u = e'.1 ∨ u = e'.2) :
    colOf (outEdges es) f (40 + u, wv (labOf es e)) ≠
      colOf (outEdges es) f (40 + u, wv (labOf es e')) := by
  intro heq
  have hl := labOf_ne hok he he' hne (by
    simp only [conflict, near, Bool.or_eq_true, beq_iff_eq]
    rcases hu with rfl | rfl <;> rcases hu' with h | h <;> simp [h])
  have hl1 := labOf_lt hok he
  have hl2 := labOf_lt hok he'
  have hun : u < n := by rcases hu with rfl | rfl <;> [exact (hs.2 e he).1; exact (hs.2 e he).2.1]
  simp only [numLabels] at hl1 hl2
  let a : Fin (40 + n) := ⟨21 + labOf es e, by omega⟩
  let b : Fin (40 + n) := ⟨21 + labOf es e', by omega⟩
  let y : Fin (40 + n) := ⟨40 + u, by omega⟩
  have hay : (layerG n es f (colOf (outEdges es) f (40 + u, wv (labOf es e)))).Adj a y := by
    rw [layer_adj hnd]
    exact ⟨fun h => by simp [a, y, Fin.ext_iff] at h; omega, .inr ⟨mem_out_W hs.1 he hu, rfl⟩⟩
  have hyb : (layerG n es f (colOf (outEdges es) f (40 + u, wv (labOf es e)))).Adj y b := by
    rw [layer_adj hnd]
    exact ⟨fun h => by simp [b, y, Fin.ext_iff] at h; omega,
      .inl ⟨mem_out_W hs.1 he' hu', heq.symm⟩⟩
  refine no_path hok hnd hpl _ (a := a) (b := b) (by simp [a]) (by simp [b]) (by simp [a]; omega)
    (by simp [b]; omega) (fun h => hl (by simpa [a, b] using h)) hay
    (SimpleGraph.Walk.cons hyb SimpleGraph.Walk.nil) ?_
  intro v hv hvb
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · simp [y]
  · exact absurd rfl hvb

end Sound

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

section Sound

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem conflict_of_near {es : List (ℕ × ℕ)} {e e' : ℕ × ℕ} {x y : ℕ}
    (hx : x = e.1 ∨ x = e.2) (hy : y = e'.1 ∨ y = e'.2) (h : near es x y = true) :
    conflict es e e' = true := by
  simp only [conflict, Bool.or_eq_true]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [h]

private theorem claimB {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hs : SimpleE n es) (hnd : (outEdges es).Nodup) (hpl : ∀ c, (layerG n es f c).IsPlanar)
    {u v : ℕ} (he : (u, v) ∈ es) {e1 e2 : ℕ × ℕ} (he1 : e1 ∈ es) (hu1 : u = e1.1 ∨ u = e1.2)
    (he2 : e2 ∈ es) (hv2 : v = e2.1 ∨ v = e2.2)
    (h1 : colOf (outEdges es) f (40 + u, wv (labOf es e1)) =
      colOf (outEdges es) f (40 + u, 40 + v))
    (h2 : colOf (outEdges es) f (40 + v, wv (labOf es e2)) =
      colOf (outEdges es) f (40 + u, 40 + v)) :
    e1 = (u, v) ∧ e2 = (u, v) := by
  obtain ⟨hun, hvn, huv, hvu⟩ := hs.2 _ he
  simp only at hun hvn huv hvu
  have hl1 := labOf_lt hok he1
  have hl2 := labOf_lt hok he2
  simp only [numLabels] at hl1 hl2
  set c := colOf (outEdges es) f (40 + u, 40 + v)
  have hlab : labOf es e1 = labOf es e2 := by
    by_contra hne
    let a : Fin (40 + n) := ⟨21 + labOf es e1, by omega⟩
    let b : Fin (40 + n) := ⟨21 + labOf es e2, by omega⟩
    let y : Fin (40 + n) := ⟨40 + u, by omega⟩
    let z : Fin (40 + n) := ⟨40 + v, by omega⟩
    have hay : (layerG n es f c).Adj a y := by
      rw [layer_adj hnd]
      exact ⟨fun h => by simp [a, y, Fin.ext_iff] at h; omega, .inr ⟨mem_out_W hs.1 he1 hu1, h1⟩⟩
    have hyz : (layerG n es f c).Adj y z := by
      rw [layer_adj hnd]
      exact ⟨fun h => by simp [z, y, Fin.ext_iff] at h; omega, .inl ⟨mem_out_G he, rfl⟩⟩
    have hzb : (layerG n es f c).Adj z b := by
      rw [layer_adj hnd]
      exact ⟨fun h => by simp [z, b, Fin.ext_iff] at h; omega, .inl ⟨mem_out_W hs.1 he2 hv2, h2⟩⟩
    refine no_path hok hnd hpl c (a := a) (b := b) (by simp [a]) (by simp [b])
      (by simp [a]; omega) (by simp [b]; omega) (fun h => hne (by simpa [a, b] using h)) hay
      (SimpleGraph.Walk.cons hyz (SimpleGraph.Walk.cons hzb SimpleGraph.Walk.nil)) ?_
    intro w hw hwb
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · simp [y]
    · simp [z]
    · exact absurd rfl hwb
  have he12 : e1 = e2 := by
    by_contra hne
    refine labOf_ne hok he1 he2 hne (conflict_of_near hu1 hv2 ?_) hlab
    simp [near, he]
  subst he12
  suffices h : e1 = (u, v) from ⟨h, h⟩
  rcases hu1 with h1 | h1 <;> rcases hv2 with h2 | h2
  · omega
  · exact Prod.ext h1.symm h2.symm
  · exact absurd (by rw [show (v, u) = e1 from Prod.ext h2 h1]; exact he1) hvu
  · omega

/-- Entries containing a vertex. -/
private def incid (es : List (ℕ × ℕ)) (u : ℕ) : List (ℕ × ℕ) := es.filter fun e => e.1 = u ∨ e.2 = u

private theorem mem_incid {u : ℕ} {e : ℕ × ℕ} : e ∈ incid es u ↔ e ∈ es ∧ (u = e.1 ∨ u = e.2) := by
  simp only [incid, List.mem_filter, decide_eq_true_eq]
  constructor <;> rintro ⟨h, h' | h'⟩ <;> simp [h, h']

private theorem incid_nodup {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hs : SimpleE n es) (hnd : (outEdges es).Nodup) (hpl : ∀ c, (layerG n es f c).IsPlanar)
    (u : ℕ) :
    ((incid es u).map fun e => colOf (outEdges es) f (40 + u, wv (labOf es e))).Nodup := by
  refine (hs.1.filter _).map_on fun e he e' he' h => ?_
  by_contra hne
  exact claimA hok hs hnd hpl (mem_incid.mp he).1 (mem_incid.mp he').1 hne (mem_incid.mp he).2
    (mem_incid.mp he').2 h

private theorem listDeg_le_three {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hs : SimpleE n es) (hnd : (outEdges es).Nodup) (hpl : ∀ c, (layerG n es f c).IsPlanar)
    (u : ℕ) : listDeg es u ≤ 3 := by
  have := (incid_nodup hok hs hnd hpl u).length_le_card
  simpa [incid, listDeg] using this

private theorem exists_incid_col {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hs : SimpleE n es) (hnd : (outEdges es).Nodup) (hpl : ∀ c, (layerG n es f c).IsPlanar)
    {u : ℕ} (hu : listDeg es u = 3) (c : Fin 3) :
    ∃ e ∈ incid es u, colOf (outEdges es) f (40 + u, wv (labOf es e)) = c := by
  have hN := incid_nodup hok hs hnd hpl u
  have hcard : ((incid es u).map fun e =>
      colOf (outEdges es) f (40 + u, wv (labOf es e))).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hN, List.length_map]
    simpa [incid, listDeg] using hu
  have hc : c ∈ ((incid es u).map fun e =>
      colOf (outEdges es) f (40 + u, wv (labOf es e))).toFinset := by
    rw [hcard]; exact Finset.mem_univ c
  simpa using hc

private theorem wcol_eq {f : Fin (outEdges es).length → Fin 3} (hok : okB n es = true)
    (hs : SimpleE n es) (hnd : (outEdges es).Nodup) (hpl : ∀ c, (layerG n es f c).IsPlanar)
    (h3 : ∀ u < n, listDeg es u = 3) {t : ℕ × ℕ} (ht : t ∈ es) {u : ℕ} (hu : u = t.1 ∨ u = t.2) :
    colOf (outEdges es) f (40 + u, wv (labOf es t)) =
      colOf (outEdges es) f (40 + t.1, 40 + t.2) := by
  obtain ⟨h1n, h2n, -, -⟩ := hs.2 t ht
  obtain ⟨e1, he1, hc1⟩ := exists_incid_col hok hs hnd hpl (h3 _ h1n)
    (colOf (outEdges es) f (40 + t.1, 40 + t.2))
  obtain ⟨e2, he2, hc2⟩ := exists_incid_col hok hs hnd hpl (h3 _ h2n)
    (colOf (outEdges es) f (40 + t.1, 40 + t.2))
  have ht' : (t.1, t.2) ∈ es := ht
  obtain ⟨k1, k2⟩ := claimB hok hs hnd hpl ht' (mem_incid.mp he1).1 (mem_incid.mp he1).2
    (mem_incid.mp he2).1 (mem_incid.mp he2).2 hc1 hc2
  rcases hu with rfl | rfl
  · rw [← hc1, k1]
  · rw [← hc2, k2]

end Sound

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

private theorem exists_rep {n : ℕ} {es : List (ℕ × ℕ)}
    (e : (CubicChromaticIndex.Graph (n, es)).edgeSet) :
    ∃ t ∈ es, ∃ (h1 : t.1 < n) (h2 : t.2 < n), (e : Sym2 (Fin n)) = s(⟨t.1, h1⟩, ⟨t.2, h2⟩) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    simp only [SimpleGraph.mem_edgeSet, CubicChromaticIndex.Graph, edgeGraph,
      SimpleGraph.fromRel_adj] at he
    rcases he.2 with h | h
    · exact ⟨_, h, x.isLt, y.isLt, rfl⟩
    · exact ⟨_, h, y.isLt, x.isLt, Sym2.eq_swap⟩

private theorem sound {n : ℕ} {es : List (ℕ × ℕ)} (hok : okB n es = true)
    (hwf : GraphThickness.WellFormed (40 + n, outEdges es, 3))
    (hfe : GraphThickness.GraphThicknessFeasible (40 + n, outEdges es, 3)) :
    CubicChromaticIndex.WellFormed (n, es) ∧
      CubicChromaticIndex.CubicChromaticIndexFeasible (n, es) := by
  have hs : SimpleE n es := (wf_out hok).mp hwf
  have hnd : (outEdges es).Nodup := hwf.1.1
  obtain ⟨f, hpl⟩ := hfe
  have hpl' : ∀ c, (layerG n es f c).IsPlanar := hpl
  have hle : ∀ x, listDeg es x ≤ 3 := listDeg_le_three hok hs hnd hpl'
  have hcub := cubic_of_le hs hle (okB_eq hok)
  have h3 : ∀ u < n, listDeg es u = 3 := fun u hu => by
    rw [listDeg_le_of_cubic hs hcub u]; simp [hu]
  refine ⟨⟨hs, hcub⟩, ?_⟩
  classical
  choose rep hrep using fun e => exists_rep (n := n) (es := es) e
  refine ⟨SimpleGraph.Coloring.mk (fun e => colOf (outEdges es) f (40 + (rep e).1,
    40 + (rep e).2)) ?_⟩
  intro e e' hadj heq
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv, hv'⟩ := hadj
  obtain ⟨ht, h1, h2, hte⟩ := hrep e
  obtain ⟨ht', h1', h2', hte'⟩ := hrep e'
  have hu : (v : ℕ) = (rep e).1 ∨ (v : ℕ) = (rep e).2 := by
    rw [hte, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have hu' : (v : ℕ) = (rep e').1 ∨ (v : ℕ) = (rep e').2 := by
    rw [hte', Sym2.mem_iff] at hv'
    rcases hv' with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have htt : rep e ≠ rep e' := by
    intro h
    apply hne
    apply Subtype.ext
    rw [hte, hte', Sym2.eq_iff]
    exact .inl ⟨Fin.ext (by simp [h]), Fin.ext (by simp [h])⟩
  apply claimA hok hs hnd hpl' ht ht' htt hu hu'
  rw [wcol_eq hok hs hnd hpl' h3 ht hu, wcol_eq hok hs hnd hpl' h3 ht' hu']
  exact heq

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

section Complete

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The colour of an entry under a colouring of the line graph. -/
private noncomputable def colT (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (t : ℕ × ℕ) : Fin 3 := by
  classical
  exact if h1 : t.1 < n then if h2 : t.2 < n then
    if h3 : (CubicChromaticIndex.Graph (n, es)).Adj ⟨t.1, h1⟩ ⟨t.2, h2⟩ then
      χ ⟨s(⟨t.1, h1⟩, ⟨t.2, h2⟩), h3⟩ else 0 else 0 else 0

private theorem adj_of_mem (hs : SimpleE n es) {t : ℕ × ℕ} (ht : t ∈ es) :
    ∃ h : t.1 < n ∧ t.2 < n, (CubicChromaticIndex.Graph (n, es)).Adj ⟨t.1, h.1⟩ ⟨t.2, h.2⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := hs.2 t ht
  refine ⟨⟨h1, h2⟩, ?_⟩
  simp only [CubicChromaticIndex.Graph, edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
    Fin.mk.injEq]
  exact ⟨h3, .inl ht⟩

private theorem colT_ne (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (hs : SimpleE n es) {t t' : ℕ × ℕ} (ht : t ∈ es) (ht' : t' ∈ es) (hne : t ≠ t') {u : ℕ}
    (hu : u = t.1 ∨ u = t.2) (hu' : u = t'.1 ∨ u = t'.2) : colT χ t ≠ colT χ t' := by
  obtain ⟨h, hadj⟩ := adj_of_mem hs ht
  obtain ⟨h', hadj'⟩ := adj_of_mem hs ht'
  have hT : colT χ t = χ ⟨s(⟨t.1, h.1⟩, ⟨t.2, h.2⟩), hadj⟩ := by
    simp only [colT]; rw [dite_eq_left h.1, dite_eq_left h.2, dite_eq_left hadj]
  have hT' : colT χ t' = χ ⟨s(⟨t'.1, h'.1⟩, ⟨t'.2, h'.2⟩), hadj'⟩ := by
    simp only [colT]; rw [dite_eq_left h'.1, dite_eq_left h'.2, dite_eq_left hadj']
  rw [hT, hT']
  apply χ.valid
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  have hun : u < n := by rcases hu with rfl | rfl <;> [exact h.1; exact h.2]
  refine ⟨fun heq => hne ?_, ⟨u, hun⟩, ?_, ?_⟩
  · have := congrArg Subtype.val heq
    simp only [Sym2.eq_iff, Fin.mk.injEq] at this
    rcases this with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Prod.ext h5 h6
    · exact absurd (by rw [show (t.2, t.1) = t' from Prod.ext h6 h5]; exact ht')
        (hs.2 t ht).2.2.2
  · rcases hu with rfl | rfl <;> simp
  · rcases hu' with rfl | rfl <;> simp

end Complete

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

/-- The projection of a layer entry to its edge. -/
private def proj (e : ℕ × ℕ × Bool) : ℕ × ℕ := (e.1, e.2.1)

/-- The core layer of a core entry. -/
private def coreLayer (t : ℕ × ℕ) : Fin 3 :=
  if t ∈ (layerE 0).map proj then 0 else if t ∈ (layerE 1).map proj then 1 else 2

private theorem mem_coreLayer {t : ℕ × ℕ} (ht : t ∈ coreEdges) :
    t ∈ (layerE (coreLayer t)).map proj := by
  have h : t ∈ (layerE 0).map proj ∨ t ∈ (layerE 1).map proj ∨ t ∈ (layerE 2).map proj := by
    simpa [coreEdges, layerE, proj, List.map_append, or_assoc] using ht
  unfold coreLayer
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · exact h.resolve_left h0 |>.resolve_left h1

section Complete

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The layer of an output entry. -/
private noncomputable def gcol (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (t : ℕ × ℕ) : Fin 3 :=
  if t ∈ coreEdges then coreLayer t
  else if 40 ≤ t.2 then colT χ (t.1 - 40, t.2 - 40)
  else ((es.find? fun e => decide ((e.1 = t.1 - 40 ∨ e.2 = t.1 - 40) ∧
    wv (labOf es e) = t.2)).elim 0 (colT χ))

private theorem gcol_core (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    {t : ℕ × ℕ} (ht : t ∈ coreEdges) : gcol χ t = coreLayer t := by
  simp [gcol, ht]

private theorem gcol_G (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (e : ℕ × ℕ) : gcol χ (40 + e.1, 40 + e.2) = colT χ e := by
  have : (40 + e.1, 40 + e.2) ∉ coreEdges := fun h => by
    have := (coreEdges_lt _ h).2.2; simp only at this; omega
  simp [gcol, this]

private theorem gcol_W (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (hok : okB n es = true) {e : ℕ × ℕ} (he : e ∈ es) {u : ℕ}
    (hu : u = e.1 ∨ u = e.2) : gcol χ (40 + u, wv (labOf es e)) = colT χ e := by
  have hl := labOf_lt hok he
  simp only [numLabels] at hl
  have hnc : (40 + u, wv (labOf es e)) ∉ coreEdges := fun h => by
    have := (coreEdges_lt _ h).2.2; simp only at this; omega
  have hlt : ¬ 40 ≤ wv (labOf es e) := by simp only [wv]; omega
  simp only [gcol, hnc, hlt, ite_false, Nat.add_sub_cancel_left]
  set p : ℕ × ℕ → Bool := fun e' => decide ((e'.1 = u ∨ e'.2 = u) ∧ wv (labOf es e') =
    wv (labOf es e))
  have hp : p e = true := by
    simp only [p, decide_eq_true_eq, and_true]; exact hu.imp Eq.symm Eq.symm
  obtain ⟨e', he'⟩ : ∃ e', es.find? p = some e' := by
    rcases h : es.find? p with _ | e'
    · rw [List.find?_eq_none] at h; exact absurd hp (h e he)
    · exact ⟨e', rfl⟩
  have hm := List.mem_of_find?_eq_some he'
  have hpe := List.find?_some he'
  simp only [p, decide_eq_true_eq, wv, Nat.add_left_cancel_iff] at hpe
  have : e' = e := by
    by_contra hne
    exact labOf_ne hok hm he hne (conflict_of_near (x := u) (y := u)
      (hpe.1.imp Eq.symm Eq.symm) hu (by simp [near])) hpe.2
  rw [he', this]
  rfl

end Complete

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

section Complete

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The entry at vertex `u` of colour `c`. -/
private noncomputable def pick (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (c : Fin 3) (u : ℕ) : Option (ℕ × ℕ) :=
  es.find? fun e => decide ((e.1 = u ∨ e.2 = u) ∧ colT χ e = c)

private theorem pick_spec {χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3)}
    {c : Fin 3} {u : ℕ} {e : ℕ × ℕ} (h : pick χ c u = some e) :
    e ∈ es ∧ (e.1 = u ∨ e.2 = u) ∧ colT χ e = c := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

private theorem pick_eq (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (hs : SimpleE n es) {e : ℕ × ℕ} (he : e ∈ es) {u : ℕ} (hu : u = e.1 ∨ u = e.2) :
    pick χ (colT χ e) u = some e := by
  obtain ⟨e', he'⟩ : ∃ e', pick χ (colT χ e) u = some e' := by
    rcases h : pick χ (colT χ e) u with _ | e'
    · unfold pick at h
      rw [List.find?_eq_none] at h
      exact absurd (by simpa using hu.imp Eq.symm Eq.symm) (h e he)
    · exact ⟨e', rfl⟩
  obtain ⟨hm, hu', hc⟩ := pick_spec he'
  rw [he']
  by_contra hne
  exact colT_ne χ hs hm he (fun h => hne (by rw [h])) (hu'.imp Eq.symm Eq.symm) hu hc

/-- The anchor of a pendant index. -/
private def anc (es : List (ℕ × ℕ)) (k : Fin (es.length + 1)) : Fin 40 :=
  ⟨(21 + labOf es (es.getD k (0, 0))) % 40, Nat.mod_lt _ (by norm_num)⟩

/-- The embedding of a layer into the core layer with pendant triangles. -/
private noncomputable def phi (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (c : Fin 3) (x : Fin (40 + n)) : (Fin 40 ⊕ Fin (es.length + 1) × Bool) ⊕ Fin (40 + n) :=
  if hx : (x : ℕ) < 40 then .inl (.inl ⟨x, hx⟩)
  else (pick χ c (x - 40)).elim (.inr x) fun e =>
    .inl (.inr (⟨es.idxOf e, Nat.lt_succ_of_le List.idxOf_le_length⟩, decide (e.2 = (x : ℕ) - 40)))

private theorem phi_inj (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (c : Fin 3) : Function.Injective (phi χ c) := by
  intro x y h
  unfold phi at h
  by_cases hx : (x : ℕ) < 40 <;> by_cases hy : (y : ℕ) < 40
  · simp only [hx, hy, dite_true, Sum.inl.injEq, Fin.mk.injEq] at h
    exact Fin.ext h
  · simp only [hx, hy, dite_true, dite_false] at h
    rcases hp : pick χ c (y - 40) with _ | e <;> simp [hp] at h
  · simp only [hx, hy, dite_true, dite_false] at h
    rcases hp : pick χ c (x - 40) with _ | e <;> simp [hp] at h
  · simp only [hx, hy, dite_false] at h
    rcases hp : pick χ c (x - 40) with _ | e <;> rcases hq : pick χ c (y - 40) with _ | e' <;>
      simp only [hp, hq, Option.elim_none, Option.elim_some, Sum.inr.injEq, reduceCtorEq,
        Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    · exact h
    · obtain ⟨he, hu, -⟩ := pick_spec hp
      obtain ⟨he', hu', -⟩ := pick_spec hq
      have hee : e = e' := by
        rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr he),
          ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr he')]
        simp only [h.1]
      subst hee
      have h2 := h.2
      apply Fin.ext
      by_cases k : e.2 = (x : ℕ) - 40
      · have k' : e.2 = (y : ℕ) - 40 := by simpa [k] using h2
        omega
      · have k' : ¬ e.2 = (y : ℕ) - 40 := by simpa [k] using h2
        have a1 := hu.resolve_right k
        have a2 := hu'.resolve_right k'
        omega

end Complete

open MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.Karp (edgeGraph)

section Complete

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The layer assignment of the completeness proof. -/
private noncomputable def fcol
    (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3)) :
    Fin (outEdges es).length → Fin 3 := fun j => gcol χ ((outEdges es).get j)

private theorem colOf_fcol (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    {t : ℕ × ℕ} (ht : t ∈ outEdges es) : colOf (outEdges es) (fcol χ) t = gcol χ t := by
  simp [colOf, ht, fcol, List.getElem_idxOf]

/-- The core layer with pendant triangles. -/
private abbrev extG (es : List (ℕ × ℕ)) (c : Fin 3) :=
  pendExt (β := Fin (40 + n)) (edgeGraph 40 ((layerE c).map fun e => (e.1, e.2.1))) (anc es)

private theorem phi_edge (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (hok : okB n es = true) (hs : SimpleE n es) (c : Fin 3) {t : ℕ × ℕ}
    (ht : t ∈ outEdges es) (hc : gcol χ t = c) {x y : Fin (40 + n)} (hx : (x : ℕ) = t.1)
    (hy : (y : ℕ) = t.2) : (extG (n := n) es c).Adj (phi χ c x) (phi χ c y) := by
  rcases mem_outEdges.mp ht with h | h | h
  · -- a core entry of layer `c`
    rw [gcol_core χ h] at hc
    have hm := mem_coreLayer h
    rw [hc] at hm
    obtain ⟨h1, h2, -⟩ := coreEdges_lt t h
    have ex : phi χ c x = .inl (.inl ⟨t.1, by omega⟩) := by
      simp only [phi, show (x : ℕ) < 40 by omega, dite_true, Sum.inl.injEq]
      exact Fin.ext hx
    have ey : phi χ c y = .inl (.inl ⟨t.2, by omega⟩) := by
      simp only [phi, show (y : ℕ) < 40 by omega, dite_true, Sum.inl.injEq]
      exact Fin.ext hy
    rw [ex, ey]
    simp only [extG, pendExt, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq, Fin.mk.injEq,
      edgeGraph]
    exact ⟨by omega, .inl ⟨by omega, .inl hm⟩⟩
  · -- an edge of the cubic graph
    obtain ⟨e, he, rfl⟩ := mem_shiftE.mp h
    rw [gcol_G] at hc
    subst hc
    obtain ⟨-, -, h3, -⟩ := hs.2 e he
    have ex : phi χ (colT χ e) x =
        .inl (.inr (⟨es.idxOf e, Nat.lt_succ_of_le List.idxOf_le_length⟩, false)) := by
      simp only [phi, show ¬ (x : ℕ) < 40 by omega, dite_false]
      rw [show (x : ℕ) - 40 = e.1 by omega, pick_eq χ hs he (.inl rfl)]
      simp [h3.symm]
    have ey : phi χ (colT χ e) y =
        .inl (.inr (⟨es.idxOf e, Nat.lt_succ_of_le List.idxOf_le_length⟩, true)) := by
      simp only [phi, show ¬ (y : ℕ) < 40 by omega, dite_false]
      rw [show (y : ℕ) - 40 = e.2 by omega, pick_eq χ hs he (.inr rfl)]
      simp
    rw [ex, ey]
    simp [extG, pendExt]
  · -- a W-edge
    obtain ⟨e, he, ht'⟩ := (mem_wEdges_greedy hs.1).mp h
    have hl := labOf_lt hok he
    simp only [numLabels] at hl
    obtain ⟨u, hu, rfl⟩ : ∃ u, (u = e.1 ∨ u = e.2) ∧ t = (40 + u, wv (labOf es e)) := by
      rcases ht' with h' | h'
      · exact ⟨e.1, .inl rfl, h'⟩
      · exact ⟨e.2, .inr rfl, h'⟩
    rw [gcol_W χ hok he hu] at hc
    subst hc
    have ex : phi χ (colT χ e) x =
        .inl (.inr (⟨es.idxOf e, Nat.lt_succ_of_le List.idxOf_le_length⟩,
          decide (e.2 = u))) := by
      simp only [phi, show ¬ (x : ℕ) < 40 by simp at hx; omega, dite_false]
      rw [show (x : ℕ) - 40 = u by simp at hx; omega, pick_eq χ hs he hu]
      rfl
    have ey : phi χ (colT χ e) y = .inl (.inl ⟨21 + labOf es e, by omega⟩) := by
      simp only [phi, show (y : ℕ) < 40 by simp [wv] at hy; omega, dite_true, Sum.inl.injEq]
      exact Fin.ext (by simpa [wv] using hy)
    have ha : anc es ⟨es.idxOf e, Nat.lt_succ_of_le List.idxOf_le_length⟩ =
        ⟨21 + labOf es e, by omega⟩ := by
      apply Fin.ext
      simp only [anc]
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr he),
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr he)]
      omega
    rw [ex, ey]
    simp only [extG, pendExt, SimpleGraph.fromRel_adj, ne_eq]
    exact ⟨by simp, .inr ha.symm⟩

private theorem phi_hom (χ : (CubicChromaticIndex.Graph (n, es)).lineGraph.Coloring (Fin 3))
    (hok : okB n es = true) (hs : SimpleE n es) (hnd : (outEdges es).Nodup) (c : Fin 3)
    {x y : Fin (40 + n)} (hxy : (layerG n es (fcol χ) c).Adj x y) :
    (extG (n := n) es c).Adj (phi χ c x) (phi χ c y) := by
  rw [layer_adj hnd] at hxy
  obtain ⟨-, ⟨hm, hc⟩ | ⟨hm, hc⟩⟩ := hxy
  · rw [colOf_fcol χ hm] at hc
    exact phi_edge χ hok hs c hm hc rfl rfl
  · rw [colOf_fcol χ hm] at hc
    exact (phi_edge χ hok hs c hm hc rfl rfl).symm

private theorem complete (hok : okB n es = true) (hwf : CubicChromaticIndex.WellFormed (n, es))
    (hfe : CubicChromaticIndex.CubicChromaticIndexFeasible (n, es)) :
    GraphThickness.WellFormed (40 + n, outEdges es, 3) ∧
      GraphThickness.GraphThicknessFeasible (40 + n, outEdges es, 3) := by
  have hs : SimpleE n es := hwf.1
  have hw := (wf_out hok).mpr hs
  refine ⟨hw, ?_⟩
  obtain ⟨χ⟩ := hfe
  refine ⟨fcol χ, fun c => ?_⟩
  have hT := book_of_list 40 (layerE c) (fun v => (posL c).getD v 0) (pos_inj c) (layer_chk c)
  have hE : (extG (n := n) es c).IsPlanar := pendExt_planar _ hT (anc es)
  exact MetaMathlibExt.FiveColor.planar_of_injective_hom hE
    ⟨phi χ c, fun h => phi_hom χ hok hs hw.1.1 c h⟩ (phi_inj χ c)

end Complete

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

private theorem redInst_iff (i : ℕ × List (ℕ × ℕ)) :
    (CubicChromaticIndex.WellFormed i ∧ CubicChromaticIndex.CubicChromaticIndexFeasible i) ↔
      (GraphThickness.WellFormed (redInst i) ∧
        GraphThickness.GraphThicknessFeasible (redInst i)) := by
  obtain ⟨n, es⟩ := i
  by_cases hok : okB n es = true
  · simp only [redInst, hok, ite_true]
    exact ⟨fun h => complete hok h.1 h.2, fun h => sound hok h.1 h.2⟩
  · simp only [redInst, hok]
    refine ⟨fun h => absurd (okB_of_wf h.1) hok, fun h => ?_⟩
    exact absurd h.1.2 (by simp)

/-- The reduction on bit strings. -/
private noncomputable def red (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ℕ × List (ℕ × ℕ)) x).elim (0, [], 0) redInst)

private theorem red_correct (x : List Bool) :
    CubicChromaticIndex.cubicChromaticIndexDec x = GraphThickness.graphThicknessDec (red x) := by
  unfold CubicChromaticIndex.cubicChromaticIndexDec GraphThickness.graphThicknessDec red
  rw [bitDecode_bitEncode]
  rcases h : bitDecode (α := ℕ × List (ℕ × ℕ)) x with _ | i
  · simp only [Option.elim_none]
    symm
    simp [GraphThickness.WellFormed]
  · exact decide_eq_decide.mpr (redInst_iff i)

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

section Poly

variable {α δ β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding δ]
  [MetaMathlibExt.BitstringEncoding β]

@[local fun_prop]
private theorem polyRaw_greedy_comp {h : α → List (ℕ × ℕ)} (hh : PolyRaw h) :
    PolyRaw fun a => greedy (h a) := hh.comp polyRaw_greedy

@[local fun_prop]
private theorem polyRaw_zip_comp {l : α → List δ} {m : α → List β} (hl : PolyRaw l)
    (hm : PolyRaw m) : PolyRaw fun a => (l a).zip (m a) := (PolyRaw.pair hl hm).comp PolyRaw.zip

private theorem polyRaw_redInst : PolyRaw redInst := by
  unfold redInst okB outEdges shiftE wEdges wv
  fun_prop

end Poly

private theorem isPolyTime_red : IsPolyTime red := by
  have h := PolyRaw.decodeElim (α := ℕ × List (ℕ × ℕ))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
    polyRaw_redInst (0, [], 0)
  exact MetaMathlibExt.ComplexityTheory.IsPolyTime.comp h
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

end Glue

/-- **SAT reduces to GRAPH THICKNESS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Mansfield (1983); Garey and Johnson (1979) list the
problem as open problem [OPEN3]. -/
public theorem satDec_polyManyOneRed_graphThickness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphThicknessDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    CubicChromaticIndex.satDec_polyManyOneRed_cubicChromaticIndex
    ⟨red, isPolyTime_red, red_correct⟩

end MetaMathlibExt.Complexity.NPComplete.GraphThickness
