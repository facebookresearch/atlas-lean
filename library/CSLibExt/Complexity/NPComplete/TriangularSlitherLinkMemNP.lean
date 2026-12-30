/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangularSlitherLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Enum

/-!
# TRIANGULAR SLITHER LINK belongs to NP

TRIANGULAR SLITHER LINK belongs to `Cslib.Complexity.NP` (`triangularSlitherLink_mem_NP`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Cycles through a list of vertices -/

-- The edges of the closed walk through the vertices of `V` in order.
private def loopEdges (V : List (ℕ × ℕ)) : List (Sym2 (ℕ × ℕ)) :=
  List.zipWith (fun a b => s(a, b)) V (V.tail ++ V.take 1)

private theorem exists_cycle {G : SimpleGraph (ℕ × ℕ)} {V : List (ℕ × ℕ)} (hn : 2 < V.length)
    (hd : V.Nodup) (ha : List.Forall₂ G.Adj V (V.tail ++ V.take 1)) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.edges = loopEdges V := by
  obtain ⟨a, V', rfl⟩ : ∃ a V', V = a :: V' := List.exists_cons_of_length_pos (by omega)
  have hne : a :: (V' ++ [a]) ≠ [] := List.cons_ne_nil _ _
  have hdrop : (a :: (V' ++ [a])).dropLast = a :: V' := by
    rw [← List.cons_append, List.dropLast_concat]
  have hchain : (a :: (V' ++ [a])).IsChain G.Adj := by
    rw [List.isChain_iff_forall₂, hdrop]
    simpa using ha
  let c : G.Walk a a := (SimpleGraph.Walk.ofSupport _ hne hchain).copy rfl (by simp)
  have hs : c.support = a :: (V' ++ [a]) :=
    (SimpleGraph.Walk.support_copy _ _ _).trans (SimpleGraph.Walk.support_ofSupport _ _)
  have hlen : c.length = V'.length + 1 := by
    have h := c.length_support
    rw [hs] at h
    simp at h
    omega
  simp only [List.length_cons] at hn
  refine ⟨a, c, ?_, ?_⟩
  · have hnil : ¬c.Nil := by
      rw [← SimpleGraph.Walk.length_eq_zero_iff]
      omega
    rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length, SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_dropLast hnil, hs, hdrop]
    exact ⟨hd, by omega⟩
  · rw [SimpleGraph.Walk.edges_eq_zipWith_support, hs, loopEdges, List.tail_cons,
      ← List.cons_append, ← List.append_nil (V' ++ [a]), List.zipWith_append (by simp)]
    simp

private theorem loop_of_cycle {G : SimpleGraph (ℕ × ℕ)} {u : ℕ × ℕ} {c : G.Walk u u}
    (hc : c.IsCycle) :
    2 < c.support.dropLast.length ∧ c.support.dropLast.Nodup ∧
      List.Forall₂ G.Adj c.support.dropLast
        (c.support.dropLast.tail ++ c.support.dropLast.take 1) ∧
      loopEdges c.support.dropLast = c.edges := by
  have h3 := hc.three_le_length
  obtain ⟨t, ht⟩ : ∃ t, c.support = u :: t := ⟨c.support.tail, c.cons_tail_support.symm⟩
  have hlt : t.length = c.length := by
    have h := c.length_support
    rw [ht] at h
    simp at h
    omega
  have htne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : t.getLast htne = u := by
    have h := c.getLast_support
    simp only [ht, List.getLast_cons htne] at h
    exact h
  have ht' : t.dropLast ++ [u] = t := by
    rw [← hlast]
    exact List.dropLast_concat_getLast htne
  have hdrop : c.support.dropLast = u :: t.dropLast := by
    rw [ht, List.dropLast_cons_of_ne_nil htne]
  have hrot : c.support.dropLast.tail ++ c.support.dropLast.take 1 = t := by
    rw [hdrop]
    simpa using ht'
  have htail : c.support.tail = t := by rw [ht, List.tail_cons]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdrop, List.length_cons, List.length_dropLast]
    omega
  · have h := (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1
    rwa [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_dropLast hc.not_nil] at h
  · have h := List.isChain_iff_forall₂.mp c.isChain_adj_support
    rwa [hrot, ← htail]
  · have key : u :: t = (u :: t.dropLast) ++ [u] := by rw [List.cons_append, ht']
    have hz : ∀ m : List (ℕ × ℕ), (u :: t.dropLast).length = m.length →
        List.zipWith (fun a b => s(a, b)) ((u :: t.dropLast) ++ [u]) m =
          List.zipWith (fun a b => s(a, b)) (u :: t.dropLast) m := fun m hm => by
      rw [← List.append_nil m, List.zipWith_append hm]
      simp
    rw [SimpleGraph.Walk.edges_eq_zipWith_support, loopEdges, hrot, htail, hdrop, ht, key,
      hz t (by simp; omega)]

/-! ### The check -/

-- The steps of the closed walk through the vertices of `V` in order, as ordered pairs.
private def steps (V : List (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  V.zip (V.tail ++ V.take 1)

private theorem mem_loopEdges {V : List (ℕ × ℕ)} {a b : ℕ × ℕ} :
    s(a, b) ∈ loopEdges V ↔ (a, b) ∈ steps V ∨ (b, a) ∈ steps V := by
  have h : loopEdges V = (steps V).map fun p => s(p.1, p.2) := by
    rw [loopEdges, steps, List.map_zip_eq_zipWith]
    rfl
  rw [h, List.mem_map]
  constructor
  · rintro ⟨⟨c, d⟩, hm, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl hm, .inr hm]
  · rintro (hm | hm)
    exacts [⟨_, hm, rfl⟩, ⟨_, hm, Sym2.eq_swap⟩]

-- `q` is the grid neighbour of `p` to its right on the same line, or one on the next line.
private def rightOf (p q : ℕ × ℕ) : Bool :=
  (decide (q.2 = p.2) && decide (q.1 = p.1 + 1)) || (decide (q.2 = p.2 + 1) &&
    (decide (q.1 = p.1) || if p.2 % 2 = 0 then decide (p.1 = q.1 + 1) else decide (q.1 = p.1 + 1)))

-- Adjacency of the two points of `e` in the grid with `h` rows of length `w`.
private def gridStep (w h : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  decide (e.1.1 ≤ w) && decide (e.1.2 ≤ h) && decide (e.2.1 ≤ w) && decide (e.2.2 ≤ h) &&
    (rightOf e.1 e.2 || rightOf e.2 e.1)

private theorem gridStep_iff (i : TriangularSlitherLinkInstance) (e : (ℕ × ℕ) × (ℕ × ℕ)) :
    gridStep ((i.headD []).length / 2) i.length e = true ↔ (Graph i).Adj e.1 e.2 := by
  rw [graph_adj_iff]
  simp only [gridStep, rightOf]
  split_ifs <;> simp [and_assoc]

-- The sides of triangle `k` of row `y`, as ordered pairs of corners.
private def sidePairs (y k : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if (y + k) % 2 = 0 then
    [((k / 2, y), (k / 2 + 1, y)), ((k / 2 + 1, y), (k / 2 + y % 2, y + 1)),
      ((k / 2, y), (k / 2 + y % 2, y + 1))]
  else
    [((k / 2, y + 1), (k / 2 + 1, y + 1)), ((k / 2 + 1, y + 1), (k / 2 + 1 - y % 2, y)),
      ((k / 2, y + 1), (k / 2 + 1 - y % 2, y))]

-- The number of sides of triangle `k` of row `y` among the steps `Z`, in either direction.
private def count (Z : List ((ℕ × ℕ) × (ℕ × ℕ))) (y k : ℕ) : ℕ :=
  ((sidePairs y k).filter fun e => decide (e ∈ Z) || decide ((e.2, e.1) ∈ Z)).length

private theorem count_steps (V : List (ℕ × ℕ)) (y k : ℕ) :
    count (steps V) y k = (sides y k).countP (· ∈ loopEdges V) := by
  have h : sides y k = (sidePairs y k).map fun e => s(e.1, e.2) := by
    rw [sides_eq, sidePairs]
    split_ifs <;> rfl
  rw [h, List.countP_map, List.countP_eq_length_filter, count]
  congr 2
  funext e
  simp [mem_loopEdges]

-- The check of an instance `z.1` against the list `z.2` of the vertices of a cycle in order: the
-- instance is well formed, `z.2` lists more than two distinct vertices, consecutive ones adjacent
-- in the grid and the last adjacent to the first, and every positive clue is one more than the
-- number of sides of its triangle on the cycle.
private def check (z : TriangularSlitherLinkInstance × List (ℕ × ℕ)) : Bool :=
  decide (1 < z.1.length) && decide (0 < (z.1.headD []).length / 2) &&
    (z.1.all fun row => decide (row.length = 2 * ((z.1.headD []).length / 2))) &&
    decide (2 < z.2.length) && decide (z.2.dedup = z.2) &&
    ((steps z.2).all fun e => gridStep ((z.1.headD []).length / 2) z.1.length e) &&
    z.1.zipIdx.all fun r => r.1.zipIdx.all fun c =>
      decide (c.1 = 0) || decide (c.1 = count (steps z.2) r.2 c.2 + 1)

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2 PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check count sidePairs gridStep rightOf steps
  simp only [← List.drop_one]
  fun_prop

private theorem check_iff {i : TriangularSlitherLinkInstance} {V : List (ℕ × ℕ)} :
    check (i, V) = true ↔ WellFormed i ∧ 2 < V.length ∧ V.Nodup ∧
      List.Forall₂ (Graph i).Adj V (V.tail ++ V.take 1) ∧
      ∀ y < i.length, ∀ k < 2 * ((i.headD []).length / 2), 0 < (i.getD y []).getD k 0 →
        (sides y k).countP (· ∈ loopEdges V) + 1 = (i.getD y []).getD k 0 := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.dedup_eq_self, count_steps, List.forall_mem_zipIdx', wellFormed_iff,
    List.forall₂_iff_zip, gridStep_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hrow =>
    and_congr_right fun hn => and_congr_right fun _ => ?_
  have hlen : V.length = (V.tail ++ V.take 1).length := by simp; omega
  simp only [hlen.symm, true_and, steps]
  refine and_congr ⟨fun h _ _ hm => h _ hm, fun h _ hm => h hm⟩
    (forall₂_congr fun y hy => forall_congr' fun k => ?_)
  rw [← hrow _ (List.getElem_mem hy), List.getD_eq_getElem _ _ hy]
  refine forall_congr' fun hk => ?_
  rw [List.getD_eq_getElem _ _ hk]
  omega

/-! ### NP membership -/

-- A well-formed feasible instance has a list of vertices that passes the check, of encoded length
-- at most `6 (n + 1) ^ 3` for an instance of encoded length `n`.
private theorem exists_check {i : TriangularSlitherLinkInstance} (hw : WellFormed i)
    (hf : TriangularSlitherLinkFeasible i) :
    ∃ V, check (i, V) = true ∧ (bitEncode V).length ≤ 6 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨u, c, hc, hclue⟩ := (triangularSlitherLinkFeasible_iff i).mp hf
  obtain ⟨hn, hd, hadj, hedges⟩ := loop_of_cycle hc
  refine ⟨c.support.dropLast, check_iff.mpr ⟨hw, hn, hd, hadj, by rwa [hedges]⟩, ?_⟩
  have hbox := ((List.forall₂_and_left _ _).mp (hadj.imp fun p q h =>
    ⟨And.intro ((graph_adj_iff i p q).mp h).1 ((graph_adj_iff i p q).mp h).2.1, h⟩)).1
  have hH : i.length ≤ (bitEncode i).length := PolyRaw.length_le_encode_list i
  have hW : (i.headD []).length ≤ (bitEncode i).length := by
    cases i with
    | nil => simp
    | cons r i =>
      exact (PolyRaw.length_le_encode_list r).trans
        (PolyRaw.length_encode_mem_le List.mem_cons_self)
  generalize c.support.dropLast = V at hd hbox ⊢
  generalize (bitEncode i).length = n at hH hW ⊢
  have hcard : V.length ≤ (n + 1) * (n + 1) := by
    have hsub : V.toFinset ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := fun q hq => by
      obtain ⟨h₁, h₂⟩ := hbox q (List.mem_toFinset.mp hq)
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    simpa [List.toFinset_card_of_nodup hd] using Finset.card_le_card hsub
  have hpt : ∀ q ∈ V, (bitEncode q).length ≤ 3 * n + 1 := fun q hq => by
    obtain ⟨h₁, h₂⟩ := hbox q hq
    have h₃ := Cslib.Complexity.PolyTimeKit.size_le_self q.1
    have h₄ := Cslib.Complexity.PolyTimeKit.size_le_self q.2
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega
  calc (bitEncode V).length ≤ V.length * (2 * (3 * n + 1) + 1) :=
        PolyRaw.length_encode_list_le V _ hpt
    _ ≤ (n + 1) * (n + 1) * (6 * (n + 1)) := Nat.mul_le_mul hcard (by omega)
    _ = 6 * (n + 1) ^ 3 := by ring

/-- **TRIANGULAR SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem triangularSlitherLink_mem_NP :
    triangularSlitherLinkDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    triangularSlitherLinkDec_eq_true_iff polyRaw_check (fun i V h => ?_)
    (Polynomial.C 6 * (Polynomial.X + 1) ^ 3) fun i h => ?_
  · obtain ⟨hw, hn, hd, hadj, hclue⟩ := check_iff.mp h
    obtain ⟨u, c, hc, hedges⟩ := exists_cycle hn hd hadj
    exact ⟨hw, (triangularSlitherLinkFeasible_iff i).mpr ⟨u, c, hc, by rwa [hedges]⟩⟩
  · obtain ⟨V, hV, hl⟩ := exists_check h.1 h.2
    exact ⟨V, hV, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink
