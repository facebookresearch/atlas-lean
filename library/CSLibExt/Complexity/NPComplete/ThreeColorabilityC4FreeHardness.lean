/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4FreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import Mathlib.Data.List.Induction

/-!
# SAT reduces to 3-colorability of graphs without induced four-cycles

Source: `GraphColoring.Hardness.gadget` and
`GraphColoring.satDec_polyManyOneRed_graphColoringDec` in
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness`. We reuse the gadget and the
polynomial-time reduction map unchanged.

The extra observation here is that replacing each edge `uv` by a diamond with tips `u` and
`p`, followed by the edge `pv`, creates no induced square. The two centers of the diamond
are adjacent, so the four-cycle in the diamond has a chord. To rule out squares crossing
between gadgets, we peel off the last gadget, using that no two original vertices are adjacent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free

open SimpleGraph Cslib.Complexity.Karp BitstringEncoding
open GraphColoring.Hardness GraphColoring.Transducer

-- `M` marks the two centers. A vertex outside the diamond cannot have two common
-- neighbors with a center: it sees at most one tip, and neither center.
private theorem avoids_fresh_vertices {N u v p : ℕ} {G : SimpleGraph (Fin N)} {M : Fin N → Prop}
    (center : ∀ x y, M x → (G.Adj x y ↔ x ≠ y ∧ (M y ∨ y.val = u ∨ y.val = p)))
    (tip : ∀ x y, x.val = p → G.Adj x y → M y ∨ y.val = v)
    (gap : ∀ x y, x.val = u → y.val = v → ¬G.Adj x y)
    (f : cycleGraph 4 ↪g G) (i : Fin 4) : ¬M (f i) ∧ (f i).val ≠ p := by
  have corners : ∀ a : Fin 4, ∃ b d z : Fin 4, b ≠ d ∧ a ≠ z ∧
      (cycleGraph 4).Adj a b ∧ (cycleGraph 4).Adj a d ∧ (cycleGraph 4).Adj b z ∧
      (cycleGraph 4).Adj d z ∧ ¬(cycleGraph 4).Adj a z := by decide
  have avoid (a : Fin 4) : ¬M (f a) := by
    intro ha
    obtain ⟨b, d, z, hbd, haz, hab, had, hbz, hdz, hn⟩ := corners a
    have outside : ¬(M (f z) ∨ (f z).val = u ∨ (f z).val = p) := fun h =>
      hn (f.map_adj_iff.mp ((center _ _ ha).mpr ⟨f.injective.ne haz, h⟩))
    have common (y : Fin N) (hy : G.Adj (f a) y) (hz : G.Adj y (f z)) :
        (y.val = u ∧ (f z).val ≠ v) ∨ (y.val = p ∧ (f z).val = v) := by
      rcases ((center _ _ ha).mp hy).2 with h | h | h
      · exact (outside ((center _ _ h).mp hz).2).elim
      · exact Or.inl ⟨h, fun e => gap _ _ h e hz⟩
      · exact Or.inr ⟨h, (tip _ _ h hz).resolve_left fun e => outside (Or.inl e)⟩
    have hb := common _ (f.map_adj_iff.mpr hab) (f.map_adj_iff.mpr hbz)
    have hd := common _ (f.map_adj_iff.mpr had) (f.map_adj_iff.mpr hdz)
    exact f.injective.ne hbd (Fin.ext (by grind))
  refine ⟨avoid i, fun hi => ?_⟩
  obtain ⟨b, d, -, hbd, -, hib, hid, -⟩ := corners i
  have hb := (tip _ _ hi (f.map_adj_iff.mpr hib)).resolve_left (avoid b)
  have hd := (tip _ _ hi (f.map_adj_iff.mpr hid)).resolve_left (avoid d)
  exact f.injective.ne hbd (Fin.ext (hb.trans hd.symm))

-- The first `n` labels form an independent set, and every edge already present has both
-- endpoints below `c`. The new labels `c`, `c + 1`, `c + 2` are therefore fresh.
private theorem remove_gadget {N n c u v : ℕ} {es : List (ℕ × ℕ)}
    (hu : u < n) (hv : v < n) (hc : n ≤ c)
    (old : ∀ e ∈ es, (n ≤ e.1 ∨ n ≤ e.2) ∧ e.1 < c ∧ e.2 < c)
    (h : (cycleGraph 4).IsIndContained (edgeGraph N (es ++ gadget u v c))) :
    (cycleGraph 4).IsIndContained (edgeGraph N es) := by
  obtain ⟨f⟩ := h
  let G := edgeGraph N (es ++ gadget u v c)
  let M (x : Fin N) := x.val = c ∨ x.val = c + 1
  -- A new edge joins a center to the rest of the diamond, or the new tip to `v`.
  have adj (x y : Fin N) : G.Adj x y ↔ (edgeGraph N es).Adj x y ∨ x ≠ y ∧
      ((M x ∧ (M y ∨ y.val = u ∨ y.val = c + 2)) ∨
       (M y ∧ (x.val = u ∨ x.val = c + 2)) ∨
       (x.val = c + 2 ∧ y.val = v) ∨ (y.val = c + 2 ∧ x.val = v)) := by
    simp only [G, edgeGraph, fromRel_adj, List.mem_append, gadget, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false, M, ne_eq, Fin.ext_iff]
    grind only
  have bounds (x y : Fin N) (hxy : (edgeGraph N es).Adj x y) :
      (n ≤ x.val ∨ n ≤ y.val) ∧ x.val < c ∧ y.val < c := by
    rcases hxy.2 with h | h
    · exact old _ h
    · obtain ⟨h₁, h₂, h₃⟩ := old _ h
      exact ⟨h₁.symm, h₃, h₂⟩
  have center (x y : Fin N) (hx : M x) :
      G.Adj x y ↔ x ≠ y ∧ (M y ∨ y.val = u ∨ y.val = c + 2) := by
    rw [adj]
    have bound := bounds x y
    unfold M at hx ⊢
    grind only
  have tip (x y : Fin N) (hx : x.val = c + 2) (hxy : G.Adj x y) : M y ∨ y.val = v := by
    rw [adj] at hxy
    have bound := bounds x y
    unfold M at hxy ⊢
    grind only
  have gap (x y : Fin N) (hx : x.val = u) (hy : y.val = v) : ¬G.Adj x y := by
    rw [adj]
    have bound := bounds x y
    unfold M
    grind only
  have avoid := avoids_fresh_vertices center tip gap f
  refine ⟨⟨f.toEmbedding, ?_⟩⟩
  intro i j
  change (edgeGraph N es).Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
  rw [← f.map_adj_iff, adj]
  simp [(avoid i).1, (avoid i).2, (avoid j).1, (avoid j).2]

private theorem gad_snoc (es : List (ℕ × ℕ)) (u v c : ℕ) :
    gad c (es ++ [(u, v)]) = gad c es ++ gadget u v (c + 3 * es.length) := by
  induction es generalizing c with
  | nil => simp [gad]
  | cons e es ih =>
    simp only [List.cons_append, gad, ih, List.append_assoc, List.length_cons]
    rw [show c + 3 + 3 * es.length = c + 3 * (es.length + 1) by omega]

private theorem gad_free (N n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ¬(cycleGraph 4).IsIndContained (edgeGraph N (gad n es)) := by
  induction es using List.reverseRecOn with
  | nil =>
    rintro ⟨f⟩
    have h := f.map_adj_iff.mpr (show (cycleGraph 4).Adj 0 1 by decide)
    simp [gad, edgeGraph, fromRel_adj] at h
  | append_singleton es e ih =>
    obtain ⟨u, v⟩ := e
    have he := hb (u, v) (by simp)
    have hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => hb e (List.mem_append_left _ h)
    rw [gad_snoc]
    intro h
    apply ih hs
    apply remove_gadget he.1 he.2 (Nat.le_add_right _ _) _ h
    intro e hem
    obtain ⟨a, b, d, -⟩ := (gad_good n es n le_rfl hs).2 e hem
    exact ⟨a, b, d⟩

/-- **SAT reduces to 3-COLORABILITY OF C4-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Král', Kratochvíl, Tuza
and Woeginger (2001); Emden-Weinert, Hougardy and Kreuter (1998). -/
public theorem satDec_polyManyOneRed_threeColorabilityC4Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityC4FreeDec := by
  refine ⟨convF ∘ reduceCol, isPolyTime_reduceCol.comp isPolyTime_convF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, convF_encodeE,
    ← graphColoringDec_target hb]
  have hs : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hw : WellFormed (target n es) :=
    ⟨⟨wellFormed_target hs, Nat.zero_lt_succ 2, gad_free _ n es hs⟩, rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [GraphColoring.graphColoringDec, threeColorabilityC4FreeDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, hw.1.1, true_and]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free
