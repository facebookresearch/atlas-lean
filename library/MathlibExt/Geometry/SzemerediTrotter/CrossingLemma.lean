/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.ENatENNReal
public import MathlibExt.Geometry.SzemerediTrotter.Drawing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Extended
import MathlibExt.Geometry.SzemerediTrotter.CrossingSampling

/-!
# The cubic crossing bound for graph drawings

For a drawing `D` of a finite simple graph (`SzemerediTrotter.GraphDrawing`), deleting the first
edge at every crossing leaves a crossing-free subdrawing, and averaging over vertex samples
(`CrossingSampling.cubic_bound`) bounds the number of crossings from below.

* `CrossingDeletion.cubic_bound`: given crossings whose two edges are disjoint and a bound of
  `3 * |t|` on the edges of crossing-free subdrawings, a drawing of a graph with at least `4 * |V|`
  edges has at least `|E| ^ 3 / (64 * |V| ^ 2)` crossings.
* `CrossingDeletion.crossingNumber_bound_of_normalization`: the same lower bound for
  `CrossingNumber G`, provided each drawing can be normalized without adding crossings and the
  planar bound holds for crossing-free subdrawings.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

section

noncomputable section


namespace CrossingDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev Crossing (V : Type*) := (ℝ × ℝ) × V × V × V × V

def firstEdge (x : Crossing V) : Sym2 V := s(x.2.1, x.2.2.1)

def secondEdge (x : Crossing V) : Sym2 V := s(x.2.2.2.1, x.2.2.2.2)

private def corners (x : Crossing V) : Finset V :=
  (firstEdge x).toFinset ∪ (secondEdge x).toFinset
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- If two distinct edges retained in a crossing-free subset `E` (no crossing of `D` has both of its
edges in `E`) have a common point, that point is a vertex of `D` and an endpoint of both edges. -/
theorem common_endpoint_of_intersection (D : GraphDrawing G) {E : Finset (Sym2 V)}
    (hfree : ∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E)
    {u v w z : V} (huv : G.Adj u v) (hwz : G.Adj w z)
    (huvE : s(u, v) ∈ E) (hwzE : s(w, z) ∈ E) (hne : s(u, v) ≠ s(w, z))
    {x : ℝ × ℝ} (h₁ : x ∈ Set.range (D.edgeArc huv).toFun)
    (h₂ : x ∈ Set.range (D.edgeArc hwz).toFun) :
    ∃ b ∈ s(u, v), b ∈ s(w, z) ∧ D.vertexMap b = x := by
  classical
  by_cases hx : x ∈ Set.range D.vertexMap
  · obtain ⟨b, rfl⟩ := hx
    have endpoint {a c : V} (h : G.Adj a c) (hb : D.vertexMap b ∈ Set.range (D.edgeArc h).toFun) :
        b ∈ s(a, c) := by
      by_contra hn
      simp only [Sym2.mem_iff, not_or] at hn
      exact D.no_vertex_on_edge a c b h hn.1 hn.2 hb
    exact ⟨b, endpoint huv h₁, endpoint hwz h₂, rfl⟩
  have orient {a b : V} (h : G.Adj a b) (he : s(a, b) ∈ E)
      (hx' : x ∈ Set.range (D.edgeArc h).toFun) :
      ∃ (c d : V) (hcd : G.Adj c d), s(c, d) = s(a, b) ∧ s(c, d) ∈ E ∧
        D.ind c < D.ind d ∧ x ∈ Set.range (D.edgeArc hcd).toFun := by
    rcases lt_or_gt_of_ne (fun h' => h.ne (D.ind_injective h')) with hlt | hlt
    · exact ⟨a, b, h, rfl, he, hlt, hx'⟩
    · exact ⟨b, a, G.adj_symm h, Sym2.eq_swap, Sym2.eq_swap ▸ he, hlt,
        D.no_double_edge a b h ▸ hx'⟩
  obtain ⟨a, b, hab, habEq, habE, habLt, habX⟩ := orient huv huvE h₁
  obtain ⟨c, d, hcd, hcdEq, hcdE, hcdLt, hcdX⟩ := orient hwz hwzE h₂
  have hne' : ({a, b} : Set V) ≠ {c, d} := by
    intro he
    apply hne
    rw [← habEq, ← hcdEq]
    apply SetLike.coe_injective
    simpa only [Sym2.coe_mk] using he
  have impossible {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
      (habE : s(a, b) ∈ E) (hcdE : s(c, d) ∈ E)
      (habLt : D.ind a < D.ind b) (hcdLt : D.ind c < D.ind d)
      (hOrder : D.ind a < D.ind c ∨ (D.ind a = D.ind c ∧ D.ind b < D.ind d))
      (hne : ({a, b} : Set V) ≠ {c, d})
      (habX : x ∈ Set.range (D.edgeArc hab).toFun) (hcdX : x ∈ Set.range (D.edgeArc hcd).toFun) :
      False := by
    have hcross := (D.crossings_spec x a b c d).mpr
      ⟨hab, hcd, habLt, hcdLt, hOrder, hne, habX, hcdX, hx⟩
    exact (hfree _ hcross).elim (fun h => h habE) (fun h => h hcdE)
  exfalso
  rcases lt_trichotomy (D.ind a) (D.ind c) with hac | hac | hca
  · exact impossible hab hcd habE hcdE habLt hcdLt (Or.inl hac) hne' habX hcdX
  · rcases lt_trichotomy (D.ind b) (D.ind d) with hbd | hbd | hdb
    · exact impossible hab hcd habE hcdE habLt hcdLt (Or.inr ⟨hac, hbd⟩) hne' habX hcdX
    · obtain rfl := D.ind_injective hac
      obtain rfl := D.ind_injective hbd
      exact hne' rfl
    · exact impossible hcd hab hcdE habE hcdLt habLt (Or.inr ⟨hac.symm, hdb⟩)
        hne'.symm hcdX habX
  · exact impossible hcd hab hcdE habE hcdLt habLt (Or.inl hca) hne'.symm hcdX habX

/-- The cubic bound for a drawing `D` of `G`: if the two edges at every crossing are disjoint
(`hdisjoint`), every set of edges of `G` with ends in a vertex set `t` and no crossing with both
edges in the set has at most `3 * |t|` elements (`hplanar`), and `G` has at least `4 * |V|` edges
(`hdense`), then `D` has at least `|E| ^ 3 / (64 * |V| ^ 2)` crossings. The proof deletes the first
edge at every crossing that survives in a random vertex sample, which leaves a crossing-free
subdrawing, and averages with `CrossingSampling.cubic_bound`. -/
theorem cubic_bound (D : GraphDrawing G)
    (hdisjoint : ∀ x ∈ D.crossings, Disjoint (firstEdge x).toFinset (secondEdge x).toFinset)
    (hplanar : ∀ (t : Finset V) (E : Finset (Sym2 V)),
      E ⊆ G.edgeFinset →
      (∀ e ∈ E, e.toFinset ⊆ t) →
      (∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E) →
      E.card ≤ 3 * t.card)
    (hdense : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ (D.numCrossings : ℝ) := by
  classical
  simpa only [Finset.card_univ, GraphDrawing.numCrossings] using
    (CrossingSampling.cubic_bound Finset.univ G.edgeFinset D.crossings Sym2.toFinset corners
      (fun e he => ⟨Finset.subset_univ _, Sym2.card_toFinset_of_not_isDiag _
        (G.not_isDiag_of_mem_edgeFinset he)⟩) (by
        rintro ⟨p, u, v, w, z⟩ hx
        obtain ⟨huv, hwz, _⟩ := (D.crossings_spec p u v w z).mp hx
        have h := hdisjoint (p, u, v, w, z) hx
        change Disjoint s(u, v).toFinset s(w, z).toFinset at h
        refine ⟨Finset.subset_univ _, ?_⟩
        change (s(u, v).toFinset ∪ s(w, z).toFinset).card = 4
        rw [Finset.card_union_of_disjoint h, Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq,
          Finset.card_pair huv.ne, Finset.card_pair hwz.ne]) (by simpa using hdense) (by
        intro t _
        let sampled := G.edgeFinset.filter fun e => e.toFinset ⊆ t
        let live := D.crossings.filter fun x => corners x ⊆ t
        let removed := live.image firstEdge
        let kept := sampled \ removed
        have hkept : kept ⊆ sampled := Finset.sdiff_subset
        have hfree (x : Crossing V) (hx : x ∈ D.crossings) :
            firstEdge x ∉ kept ∨ secondEdge x ∉ kept := by
          by_contra! h
          have hfirst := (Finset.mem_filter.mp (hkept h.1)).2
          have hsecond := (Finset.mem_filter.mp (hkept h.2)).2
          have hlive : x ∈ live := Finset.mem_filter.mpr ⟨hx, Finset.union_subset hfirst hsecond⟩
          exact (Finset.mem_sdiff.mp h.1).2 (Finset.mem_image_of_mem firstEdge hlive)
        have hsmall := hplanar t kept (hkept.trans (Finset.filter_subset _ _))
          (fun e he => (Finset.mem_filter.mp (hkept he)).2) hfree
        have hcards : sampled.card ≤ kept.card + removed.card := by
          have hsub : sampled ⊆ kept ∪ removed := by
            intro e he
            by_cases h : e ∈ removed
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact hcards.trans (Nat.add_le_add hsmall Finset.card_image_le)))

end CrossingDeletion


end

end

section

noncomputable section


namespace CrossingDeletion

/-- The bound `(1 / 64) * |E| ^ 3 / |V| ^ 2 ≤ CrossingNumber G` for a graph `G` with at least
`4 * |V|` edges (`dense`), provided each drawing can be normalized without increasing its crossing
count so that the two edges at every crossing are disjoint (`normalize`), and every crossing-free
set of edges within a vertex set `t` has at most `3 * |t|` elements (`planar`). The proof applies
`cubic_bound` to the normalized drawings. -/
theorem crossingNumber_bound_of_normalization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (normalize : ∀ D : GraphDrawing G, ∃ D' : GraphDrawing G,
      D'.numCrossings ≤ D.numCrossings ∧
        ∀ x ∈ D'.crossings, Disjoint (firstEdge x).toFinset (secondEdge x).toFinset)
    (planar : ∀ (D : GraphDrawing G) (t : Finset V) (E : Finset (Sym2 V)),
      E ⊆ G.edgeFinset → (∀ e ∈ E, e.toFinset ⊆ t) →
      (∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E) →
      E.card ≤ 3 * t.card)
    (dense : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    ENNReal.ofReal ((1 / 64 : ℝ) * (G.edgeFinset.card : ℝ) ^ 3 /
      (Fintype.card V : ℝ) ^ 2) ≤ (CrossingNumber G : ENNReal) := by
  rw [CrossingNumber, ENat.toENNReal_iInf]
  refine le_iInf fun D => ?_
  obtain ⟨D', hcount, hdisjoint⟩ := normalize D
  have bound := cubic_bound D' hdisjoint (planar D') dense
  have hform : (1 / 64 : ℝ) * (G.edgeFinset.card : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 =
      (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) := by
    rw [← div_div]
    ring
  rw [hform]
  have hcast : ((D.numCrossings : ℕ∞) : ENNReal) = ENNReal.ofReal (D.numCrossings : ℝ) := by
    simp
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal (bound.trans (by exact_mod_cast hcount))

end CrossingDeletion


end

end

end MathlibExt.Geometry.SzemerediTrotter
