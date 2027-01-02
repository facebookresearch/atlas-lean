/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5FreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness

/-!
# SAT reduces to 3-COLORABILITY OF (C4,C5)-FREE GRAPHS

The reduction is the one from SAT to GRAPH COLORING in `GraphColoring.Hardness`, whose instances
have the color bound `K = 3`. This module shows that their graphs have no induced `C_4` and no
induced `C_5`, so the same map reduces SAT to the restricted problem.

These graphs come from 3-COLOR instances by replacing every listed edge `(u, v)` by a gadget: three
new vertices that form a triangle, two of them joined to `u` and the third to `v`. Call the vertices
of the 3-COLOR instance old. Every edge of the gadget graph has a new endpoint, every new vertex has
exactly one old neighbor, and any two new neighbors of a new vertex are adjacent. Hence an induced
path on three vertices has exactly one old vertex. In an induced cycle of length at least 4, any
three consecutive vertices form an induced path, and each vertex lies on three of these paths. So
the length is three times the number of old vertices, which rules out 4 and 5.

Source: derived here. `ThreeColorabilityC4C5FreeDefs` lists the sources for the underlying
NP-hardness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free

open Cslib.Complexity.Karp
open GraphColoring.Hardness GraphColoring.Transducer
open SimpleGraph (cycleGraph)

-- `x` and `y` are the endpoints of a listed edge, in either order.
private def Link (es : List (ℕ × ℕ)) (x y : ℕ) : Prop := (x, y) ∈ es ∨ (y, x) ∈ es

-- The new vertices `c`, `c + 1`, `c + 2` of a gadget form a triangle, and each of them has one old
-- neighbor.
private theorem link_gadget {u v c x y : ℕ} : Link (gadget u v c) x y ↔
    (x ≠ y ∧ (c ≤ x ∧ x < c + 3) ∧ c ≤ y ∧ y < c + 3) ∨
      ((c ≤ x ∧ x < c + 3) ∧ y = if x = c + 2 then v else u) ∨
      ((c ≤ y ∧ y < c + 3) ∧ x = if y = c + 2 then v else u) := by
  simp only [Link, gadget, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · split_ifs <;> omega
  · split_ifs <;> grind

-- The old vertices are those below `n`. Every edge has a new endpoint, and an induced path
-- `x, y, z` has exactly one old vertex.
private theorem link_gad {n : ℕ} : ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c →
    (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
    (∀ x y, Link (gad c es) x y → (x < n ∨ c ≤ x) ∧ (y < n ∨ c ≤ y) ∧ (c ≤ x ∨ c ≤ y)) ∧
      ∀ x y z, Link (gad c es) x y → Link (gad c es) y z → x ≠ z → ¬ Link (gad c es) x z →
        (x < n ∧ n ≤ y ∧ n ≤ z) ∨ (n ≤ x ∧ y < n ∧ n ≤ z) ∨ (n ≤ x ∧ n ≤ y ∧ z < n)
  | [], _, _, _ => by simp [Link, gad]
  | (u, v) :: es, c, hc, hb => by
    have huv := hb (u, v) List.mem_cons_self
    obtain ⟨ih₁, ih₂⟩ := link_gad es (c + 3) (by omega) fun e he =>
      hb e (List.mem_cons_of_mem _ he)
    have cons (x y : ℕ) : Link (gad c ((u, v) :: es)) x y ↔
        Link (gadget u v c) x y ∨ Link (gad (c + 3) es) x y := by
      simp only [Link, gad, List.mem_append, or_or_or_comm]
    simp only [cons, link_gadget]
    grind (splits := 20)

-- The hypothesis `path` says that any three consecutive vertices of `C_k` form an induced path.
private theorem not_isIndContained_target {n k : ℕ} [NeZero k] {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hk : ¬ 3 ∣ k)
    (path : ∀ i : Fin k, (cycleGraph k).Adj i (i + 1) ∧ (cycleGraph k).Adj (i + 1) (i + 2) ∧
      i ≠ i + 2 ∧ ¬ (cycleGraph k).Adj i (i + 2)) :
    ¬ (cycleGraph k).IsIndContained (GraphColoring.Graph (target n es)) := by
  rintro ⟨f⟩
  have link (i j : Fin k) : (cycleGraph k).Adj i j ↔
      f i ≠ f j ∧ Link (gad n es) (f i) (f j) := (f.map_adj_iff (v := i) (w := j)).symm
  let old (i : Fin k) : ℕ := if (f i).val < n then 1 else 0
  have one (i : Fin k) : old i + old (i + 1) + old (i + 2) = 1 := by
    obtain ⟨h₁, h₂, hne, h₃⟩ := path i
    have hf := f.injective.ne hne
    have := (link_gad es n le_rfl hb).2 _ _ _ ((link _ _).mp h₁).2 ((link _ _).mp h₂).2
      (Fin.val_ne_of_ne hf) fun h => h₃ ((link _ _).mpr ⟨hf, h⟩)
    simp only [old]
    split_ifs <;> omega
  have shift (a : Fin k) : ∑ i, old (i + a) = ∑ i, old i := Equiv.sum_comp (Equiv.addRight a) old
  have sum := Fintype.sum_congr _ _ one
  simp only [Finset.sum_add_distrib, shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at sum
  exact hk ⟨∑ i, old i, by omega⟩

/-- **SAT reduces to 3-COLORABILITY OF (C4,C5)-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Král', Kratochvíl, Tuza
and Woeginger (2001); Emden-Weinert, Hougardy and Kreuter (1998). -/
public theorem satDec_polyManyOneRed_threeColorabilityC4C5Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityC4C5FreeDec := by
  refine ⟨convF ∘ reduceCol, isPolyTime_reduceCol.comp isPolyTime_convF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw : WellFormed (target n es) :=
    ⟨⟨wellFormed_target hb', Nat.succ_pos _,
      not_isIndContained_target hb' (by decide) (by decide)⟩,
      not_isIndContained_target hb' (by decide) (by decide), rfl⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, convF_encodeE,
    ← graphColoringDec_target hb, Bool.eq_iff_iff]
  simp only [threeColorabilityC4C5FreeDec, GraphColoring.graphColoringDec,
    BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq, hw, hw.1.1, true_and]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free
