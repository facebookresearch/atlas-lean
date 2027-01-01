/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC
NUMBER), the problem restricted here;
A. Asinowski, E. Cohen, M. C. Golumbic, V. Limouzy, M. Lipshteyn, and M. Stern, "Vertex
intersection graphs of paths on a grid", Journal of Graph Algorithms and Applications 16 (2012),
129-150, doi:10.7155/jgaa.00253, Theorem 8.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringBZeroVPGDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Count

/-!
# GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP

This module proves `graphColoringBZeroVPG_mem_NP`.

A certificate for an instance `(n, E, K)` is a list of rows `(v, p, q, c)`: a vertex `v`, the lower
end `p` and the upper end `q` of a grid segment, and a color `c`. The check asks that `(n, E, K)` is
a well-formed GRAPH K-COLORABILITY instance with `3 ≤ K ≤ n`, that both ends of every edge have a
row, that every row has a horizontal or vertical segment with `p ≤ q` and a color below `K`, and
that any two rows with different vertices have meeting segments exactly when the vertices are
adjacent, and different colors when they are adjacent. For soundness, vertices without a row get
one-point segments far away from all others and color `0`.

For completeness every coordinate of a representation is replaced by its rank among the coordinates
of the edge endpoints, which keeps all coordinates at most `8 |E|`, and only the ends of edges get a
row. So a yes-instance has an accepted certificate whose encoded length is at most quadratic in that
of the instance, although `n` is binary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt BitstringEncoding BinaryNatEncoding
open Cslib.Complexity.PolyTimeKit Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

/-! ### The check on decoded instances -/

/-- A colored segment `(p, q, c)`: the grid points between the lower end `p` and the upper end `q`,
and the color `c`. -/
private abbrev Seg := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-- The certificate: rows of a vertex and its colored segment. -/
private abbrev Certificate := List (ℕ × Seg)

/-- The vertices `v` and `w` are adjacent: `E` lists `(v, w)` or `(w, v)`. -/
private def AdjP (E : List (ℕ × ℕ)) (v w : ℕ) : Prop := (v, w) ∈ E ∨ (w, v) ∈ E

/-- The lower end of each segment is at most the upper end of the other. When the lower end of each
segment is also at most its own upper end, this says that the two segments meet. -/
private def Meets (r s : Seg) : Prop := r.1 ≤ s.2.1 ∧ s.1 ≤ r.2.1

/-- A colored segment is proper: ordered, horizontal or vertical, with a color below `K`. -/
private def Proper (K : ℕ) (r : Seg) : Prop :=
  r.1 ≤ r.2.1 ∧ (r.1.1 = r.2.1.1 ∨ r.1.2 = r.2.1.2) ∧ r.2.2 < K

/-- The check of a certificate against a decoded instance. -/
private def Accepts (i : GraphColoringInstance) (C : Certificate) : Prop :=
  GraphColoring.WellFormed i ∧ (3 ≤ i.2.2 ∧ i.2.2 ≤ i.1) ∧
    (∀ e ∈ i.2.1, e.1 ∈ C.map Prod.fst ∧ e.2 ∈ C.map Prod.fst) ∧
    (∀ r ∈ C, Proper i.2.2 r.2) ∧
    ∀ r ∈ C, ∀ s ∈ C, r.1 ≠ s.1 → (AdjP i.2.1 r.1 s.1 ↔ Meets r.2 s.2) ∧
      ¬(AdjP i.2.1 r.1 s.1 ∧ r.2.2.2 = s.2.2.2)

private theorem inter_iff {a b c d : ℕ × ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  simp [Set.Icc_inter_Icc, Set.nonempty_Icc, hab, hcd, and_comm]

private theorem graph_adj_iff {i : GraphColoringInstance} {u v : Fin i.1} (h : u ≠ v) :
    (Graph i).Adj u v ↔ AdjP i.2.1 u v := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, AdjP, h]

/-- **Soundness.** An instance `(n, E, K)` with an accepted certificate is well formed, so its graph
is a `B₀`-VPG graph, and `K`-colorable. -/
private theorem sound {i : GraphColoringInstance} {C : Certificate} (h : Accepts i C) :
    WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  obtain ⟨hw, hK, hends, hprop, hpair⟩ := h
  let M := (C.map fun r => r.2.2.1.1).sum + 1
  have hM : ∀ r ∈ C, r.2.2.1.1 < M := fun r hr =>
    Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hr))
  have hex : ∀ v : ℕ, ∃ s : Seg, (v, s) ∈ C ∨
      v ∉ C.map Prod.fst ∧ s = ((M + v, 0), (M + v, 0), 0) := fun v => by
    by_cases hv : v ∈ C.map Prod.fst
    · obtain ⟨⟨_, s⟩, hs, rfl⟩ := List.mem_map.mp hv
      exact ⟨s, .inl hs⟩
    · exact ⟨_, .inr ⟨hv, rfl⟩⟩
  choose s hs using hex
  have hok : ∀ v, Proper i.2.2 (s v) := fun v => by
    rcases hs v with h | ⟨-, h⟩
    · exact hprop _ h
    · rw [h]
      exact ⟨le_rfl, .inl rfl, by dsimp only; omega⟩
  have far : ∀ v w, v ≠ w → v ∉ C.map Prod.fst → s v = ((M + v, 0), (M + v, 0), 0) →
      ¬AdjP i.2.1 v w ∧ ¬Meets (s v) (s w) := by
    refine fun v w hne hv h => ⟨?_, fun ⟨h₁, h₂⟩ => ?_⟩
    · rintro (h | h)
      exacts [hv (hends _ h).1, hv (hends _ h).2]
    · have h₁ := h₁.1
      have h₂ := h₂.1
      rcases hs w with hw | ⟨-, hw⟩
      · have := hM _ hw
        simp only [h] at h₁ this
        omega
      · simp only [h, hw] at h₁ h₂
        omega
  have key : ∀ v w, v ≠ w → (AdjP i.2.1 v w ↔ Meets (s v) (s w)) ∧
      ¬(AdjP i.2.1 v w ∧ (s v).2.2 = (s w).2.2) := by
    intro v w hne
    rcases hs v with hv | ⟨hv, hsv⟩
    · rcases hs w with hw | ⟨hw, hsw⟩
      · exact hpair _ hv _ hw hne
      · obtain ⟨h₁, h₂⟩ := far w v hne.symm hw hsw
        exact ⟨iff_of_false (h₁ ∘ Or.symm) (h₂ ∘ And.symm), fun h => h₁ h.1.symm⟩
    · obtain ⟨h₁, h₂⟩ := far v w hne hv hsv
      exact ⟨iff_of_false h₁ h₂, fun h => h₁ h.1⟩
  refine ⟨⟨hw, hK, fun v => (s v).1, fun v => (s v).2.1, fun v => ⟨(hok v).1, (hok v).2.1⟩,
    fun u v huv => ?_⟩, ⟨SimpleGraph.Coloring.mk (fun v => ⟨(s v).2.2, (hok v).2.2⟩) ?_⟩⟩
  · rw [graph_adj_iff huv, inter_iff (hok u).1 (hok v).1]
    exact (key u v (mt Fin.ext huv)).1
  · intro u v huv heq
    exact (key u v (mt Fin.ext huv.ne)).2 ⟨(graph_adj_iff huv.ne).mp huv, congrArg Fin.val heq⟩

/-- **Completeness.** A well-formed `K`-colorable instance `(n, E, K)` has an accepted certificate,
built from a rank-compressed representation, whose encoding is at most `2 m (198 m + 15)` bits long,
where `m` is the length of the encoding of the instance. -/
private theorem complete {i : GraphColoringInstance} (hw : WellFormed i)
    (hc : GraphColoring.GraphColoringFeasible i) : ∃ C, Accepts i C ∧ (bitEncode C).length ≤
      2 * (bitEncode i).length * (198 * (bitEncode i).length + 15) := by
  obtain ⟨hg, hK, lo, hi, hseg, hadj⟩ := hw
  obtain ⟨col⟩ := hc
  -- The endpoints of the edges, their coordinates, and the rank of a coordinate.
  let V : List (Fin i.1) := i.2.1.attach.flatMap fun e =>
    [⟨e.1.1, (hg.2 _ e.2).1⟩, ⟨e.1.2, (hg.2 _ e.2).2.1⟩]
  let S : List ℕ := V.flatMap fun v => [(lo v).1, (lo v).2, (hi v).1, (hi v).2]
  let r : ℕ → ℕ := Nat.count (· ∈ S)
  have hr : ∀ {s t}, t ∈ S → (r s ≤ r t ↔ s ≤ t) := fun ht =>
    ⟨fun h => not_lt.mp fun h' => (Nat.count_strict_mono ht h').not_ge h,
      fun h => Nat.count_monotone _ h⟩
  have hV : V.length = 2 * i.2.1.length := by simp [V, List.length_flatMap, Nat.mul_comm]
  have hrS : ∀ t, r t ≤ 8 * i.2.1.length := fun t => by
    have hS : S.length = 8 * i.2.1.length := by
      simp only [S, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, hV, smul_eq_mul]
      omega
    rw [← hS, show r t = _ from Nat.count_eq_card_filter_range _ t]
    exact (Finset.card_le_card fun x hx => List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2).trans
      (List.toFinset_card_le S)
  have hmem : ∀ v ∈ V, (hi v).1 ∈ S ∧ (hi v).2 ∈ S := fun v hv =>
    ⟨List.mem_flatMap.mpr ⟨v, hv, by simp⟩, List.mem_flatMap.mpr ⟨v, hv, by simp⟩⟩
  let f : Fin i.1 → ℕ × Seg := fun v =>
    (v, (r (lo v).1, r (lo v).2), (r (hi v).1, r (hi v).2), col v)
  refine ⟨V.map f, ⟨hg, hK, fun e he => ?_, fun a ha => ?_, fun a ha b hb hne => ?_⟩, ?_⟩
  · rw [List.map_map]
    exact ⟨List.mem_map.mpr ⟨⟨e.1, (hg.2 e he).1⟩, List.mem_flatMap.mpr
        ⟨⟨e, he⟩, List.mem_attach _ _, by simp⟩, rfl⟩,
      List.mem_map.mpr ⟨⟨e.2, (hg.2 e he).2.1⟩, List.mem_flatMap.mpr
        ⟨⟨e, he⟩, List.mem_attach _ _, by simp⟩, rfl⟩⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨Nat.count_monotone _ (hseg v).1.1, Nat.count_monotone _ (hseg v).1.2⟩,
      (hseg v).2.imp (congrArg r) (congrArg r), (col v).isLt⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have huv : u ≠ v := mt (congrArg Fin.val) hne
    refine ⟨?_, fun h => col.valid ((graph_adj_iff huv).mpr h.1) (Fin.ext h.2)⟩
    rw [← graph_adj_iff huv, hadj u v huv, inter_iff (hseg u).1 (hseg v).1]
    simp only [f, Meets, Prod.le_def, hr (hmem u hu).1, hr (hmem u hu).2, hr (hmem v hv).1,
      hr (hmem v hv).2]
  · have hE : i.2.1.length ≤ (bitEncode i).length :=
      decoded_middle_list_length_le (bitDecode_bitEncode i)
    have hX : (bitEncode i).length =
        2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 + i.2.2.size) := by
      simp only [length_bitEncode_prod, length_bitEncode]
    refine (length_bitEncode_list_le (m := 99 * (bitEncode i).length + 7) fun a ha => ?_).trans
      (Nat.mul_le_mul (by rw [List.length_map, hV]; omega) (by omega))
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    have hs := fun t => (size_le_self (r t)).trans (hrS t)
    have := hs (lo v).1
    have := hs (lo v).2
    have := hs (hi v).1
    have := hs (hi v).2
    have := Nat.size_le_size v.isLt.le
    have := Nat.size_le_size (col v).isLt.le
    simp only [f, length_bitEncode_prod, length_bitEncode]
    omega

/-! ### The check is polynomial-time -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyRaw_accepts :
    PolyRaw fun z : GraphColoringInstance × Certificate => decide (Accepts z.1 z.2) := by
  simp only [Accepts, GraphColoring.WellFormed, AdjP, Meets, Proper, Prod.le_def, ne_eq,
    ← or_iff_not_imp_left, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or,
    Bool.decide_iff_dist, beq_eq_decide, decide_not, List.decide_forall_mem]
  fun_prop

end Helpers

/-- **GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem graphColoringBZeroVPG_mem_NP :
    graphColoringBZeroVPGDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hp := polyCanonical_prod hn hn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (β := Certificate)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hp) hn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hp (polyCanonical_prod hp hn))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dp (polyDecodable_prod dp dn))))
    (P := fun i => WellFormed i ∧ GraphColoring.GraphColoringFeasible i) (fun x => ?_)
    polyRaw_accepts (fun _ _ h => sound (of_decide_eq_true h))
    (2 * Polynomial.X * (198 * Polynomial.X + 15)) fun i h => ?_
  · cases h : bitDecode (α := GraphColoringInstance) x <;> simp [graphColoringBZeroVPGDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG
