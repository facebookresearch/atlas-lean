/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueHamiltonianDefs
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Combinatorial correctness of the CLIQUE to CLIQUE-on-Hamiltonian-graphs map

This module defines the join-with-clique reduction `cliqueToHam` sending a valid CLIQUE instance
`(k, G)` on `n` vertices with `k ≤ n` to the Hamiltonian graph `G ∨ K_{n+3}` on `2 * n + 3`
vertices with clique target `k + n + 3`, and invalid or out-of-range inputs to the empty bitstring.
Polynomial-time computability is proved separately in `Reduction`.

The private `edgesOfBits` membership and sublist lemmas are adapted from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits)

/- Oriented join edges `(u, v)` with `u < v` for `v = n, ..., n + c - 1`. -/
def joinEdgesPrefix (n c : ℕ) : List (ℕ × ℕ) :=
  (List.range c).flatMap fun t => (List.range (n + t)).map (·, n + t)

/- All oriented edges joining `G` (on `0 .. n - 1`) with `K_{n+3}` (on `n .. 2n + 2`). -/
def joinEdges (n : ℕ) : List (ℕ × ℕ) :=
  joinEdgesPrefix n (n + 3)

/- The target Hamiltonian CLIQUE instance `G ∨ K_{n+3}` with threshold `k + n + 3`. -/
abbrev hamInst (n k : ℕ) (bits : List Bool) : GraphColoringInstance :=
  (2 * n + 3, edgesOfBits n bits ++ joinEdges n, k + n + 3)

/- The pure reduction on bitstrings: valid instances with `k ≤ n` map to `bitEncode (hamInst ...)`,
and malformed or out-of-range inputs map to `[]`. -/
def cliqueToHam (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (hamInst n k bits)
    else []
  | none => []

private theorem mem_joinEdges {n u v : ℕ} :
    (u, v) ∈ joinEdges n ↔ u < v ∧ n ≤ v ∧ v < 2 * n + 3 := by
  simp only [joinEdges, joinEdgesPrefix, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, w, hw, rfl, rfl⟩
    omega
  · rintro ⟨huv, hnv, hv⟩
    exact ⟨v - n, by omega, u, by omega, rfl, by omega⟩

private theorem joinEdges_nodup (n : ℕ) : (joinEdges n).Nodup := by
  unfold joinEdges joinEdgesPrefix
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => List.nodup_range.map (Prod.mk_left_injective _), ?_⟩
  exact List.pairwise_lt_range.imp fun {a b} hab => by
    rw [Function.onFun, List.disjoint_left]
    intro e ha hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hb
    have h2 := congrArg Prod.snd hEq
    dsimp only at h2
    omega

private theorem edgesOfBits_sublist (n : ℕ) (bits : List Bool) :
    (edgesOfBits n bits).Sublist (pairs n) := by
  unfold edgesOfBits
  generalize pairs n = es
  induction es generalizing bits with
  | nil => simp [markedEdges]
  | cons a l ih =>
    cases bits with
    | nil => simp [markedEdges]
    | cons b w =>
      cases b
      · simpa [markedEdges] using (ih w).cons a
      · simpa [markedEdges] using (ih w).cons_cons a

private theorem edgesOfBits_bounds {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n := by
  have hp : e ∈ pairs n := (edgesOfBits_sublist n bits).subset he
  obtain ⟨u, v⟩ := e
  exact mem_pairs.mp hp

private theorem mem_edgesOfBits {n u v : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (huv : u < v) (hv : v < n) :
    (u, v) ∈ edgesOfBits n bits ↔ adjBits n bits u v = true := by
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have hlookup (b : Bool) (he : ((u, v), b) ∈ (pairs n).zip bits) :
      adjBits n bits u v = b := by
    rw [adjBits, min_eq_left huv.le, max_eq_right huv.le,
      KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) he]
    rfl
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b⟩, he, hb'⟩
    cases b with
    | false => cases hb'
    | true =>
      obtain rfl : p = (u, v) := Option.some.inj hb'
      exact hlookup true he
  · intro h
    have hm : (u, v) ∈ ((pairs n).zip bits).map Prod.fst := by
      rw [hkeys]
      exact mem_pairs.mpr ⟨huv, hv⟩
    obtain ⟨⟨p, b⟩, he, rfl : p = (u, v)⟩ := List.mem_map.mp hm
    have hbt : b = true := (hlookup b he).symm.trans h
    subst b
    exact ⟨((u, v), true), he, rfl⟩

private theorem graphColoring_wellFormed_hamInst (n k : ℕ) (bits : List Bool) :
    GraphColoring.WellFormed (hamInst n k bits) := by
  have hbounds : ∀ e ∈ edgesOfBits n bits ++ joinEdges n, e.1 < e.2 ∧ e.2 < 2 * n + 3 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · have hb := edgesOfBits_bounds h
      exact ⟨hb.1, by omega⟩
    · obtain ⟨u, v⟩ := e
      have hj := mem_joinEdges.mp h
      exact ⟨hj.1, hj.2.2⟩
  refine ⟨List.nodup_append.mpr ⟨(pairs_nodup n).sublist (edgesOfBits_sublist n bits),
    joinEdges_nodup n, ?_⟩, fun e he => ?_⟩
  · intro e h1 _ h2 rfl
    have hb1 := edgesOfBits_bounds h1
    obtain ⟨u, v⟩ := e
    have hb2 := mem_joinEdges.mp h2
    omega
  · have hb := hbounds e he
    dsimp only [hamInst]
    refine ⟨by omega, hb.2, hb.1.ne, fun hrev => ?_⟩
    have hr := hbounds (e.2, e.1) hrev
    omega

private theorem graph_hamInst_adj {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (x y : Fin (2 * n + 3)) :
    (Graph (hamInst n k bits)).Adj x y ↔
      x ≠ y ∧ (n ≤ x.val ∨ n ≤ y.val ∨ adjBits n bits x.val y.val = true) := by
  simp only [Graph, hamInst, edgeGraph, SimpleGraph.fromRel_adj, List.mem_append]
  refine and_congr_right fun hxy => ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hx : n ≤ x.val
    · exact Or.inl hx
    by_cases hy : n ≤ y.val
    · exact Or.inr (Or.inl hy)
    right; right
    rcases h with (h | h) | (h | h)
    · have hb' := edgesOfBits_bounds h
      exact (mem_edgesOfBits hb hb'.1 (by omega)).mp h
    · have hj := mem_joinEdges.mp h
      omega
    · have hb' := edgesOfBits_bounds h
      rw [adjBits_comm]
      exact (mem_edgesOfBits hb hb'.1 (by omega)).mp h
    · have hj := mem_joinEdges.mp h
      omega
  · have hne : x.val ≠ y.val := fun hval => hxy (Fin.ext hval)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · left
      by_cases hy : n ≤ y.val
      · exact Or.inr (mem_joinEdges.mpr ⟨hlt, hy, y.isLt⟩)
      · rcases h with hx | hy' | hadj
        · omega
        · omega
        · exact Or.inl ((mem_edgesOfBits hb hlt (by omega)).mpr hadj)
    · right
      by_cases hx : n ≤ x.val
      · exact Or.inr (mem_joinEdges.mpr ⟨hlt, hx, x.isLt⟩)
      · rcases h with hx' | hy | hadj
        · omega
        · omega
        · rw [adjBits_comm] at hadj
          exact Or.inl ((mem_edgesOfBits hb hlt (by omega)).mpr hadj)

/- Bijection ordering `0, n, 1, n + 1, ..., n - 1, 2n - 1, 2n, 2n + 1, 2n + 2` on `Fin (2n + 3)`. -/
private def hamCyclePerm (n : ℕ) : Equiv.Perm (Fin (2 * n + 3)) where
  toFun p :=
    if _ : p.val < 2 * n then
      if p.val % 2 = 0 then ⟨p.val / 2, by omega⟩ else ⟨n + p.val / 2, by omega⟩
    else p
  invFun v :=
    if _ : v.val < n then ⟨2 * v.val, by omega⟩
    else if _ : v.val < 2 * n then ⟨2 * (v.val - n) + 1, by omega⟩
    else v
  left_inv p := by
    apply Fin.ext
    dsimp only
    by_cases h1 : p.val < 2 * n
    · by_cases h2 : p.val % 2 = 0
      · have hlt : p.val / 2 < n := by omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte, hlt]
        omega
      · have hge : ¬ n + p.val / 2 < n := by omega
        have hlt : n + p.val / 2 < 2 * n := by omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte, hge, hlt]
        omega
    · have hge : ¬ p.val < n := by omega
      simp only [h1, ↓reduceDIte, hge]
  right_inv v := by
    apply Fin.ext
    dsimp only
    by_cases h1 : v.val < n
    · have hlt : 2 * v.val < 2 * n := by omega
      have hev : (2 * v.val) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte, hlt, hev, ↓reduceIte]
      omega
    · by_cases h2 : v.val < 2 * n
      · have hlt : 2 * (v.val - n) + 1 < 2 * n := by omega
        have hodd : ¬ (2 * (v.val - n) + 1) % 2 = 0 := by omega
        simp only [h1, ↓reduceDIte, h2, hlt, hodd, ↓reduceIte]
        omega
      · simp only [h1, ↓reduceDIte, h2]

private theorem hamCyclePerm_step (n : ℕ) (a : Fin (2 * n + 3)) :
    n ≤ (hamCyclePerm n a).val ∨ n ≤ (hamCyclePerm n (a + 1)).val := by
  by_cases ha : a.val < 2 * n
  · by_cases heven : a.val % 2 = 0
    · right
      have ha1 : (a + 1).val = a.val + 1 := by
        change (a.val + 1) % (2 * n + 3) = a.val + 1
        exact Nat.mod_eq_of_lt (by omega)
      have hlt : (a + 1).val < 2 * n := by omega
      have hodd : ¬ (a + 1).val % 2 = 0 := by omega
      simp only [hamCyclePerm, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hodd, ↓reduceIte]
      omega
    · left
      simp only [hamCyclePerm, Equiv.coe_fn_mk, ha, ↓reduceDIte, heven, ↓reduceIte]
      omega
  · left
    simp only [hamCyclePerm, Equiv.coe_fn_mk, ha, ↓reduceDIte]
    omega

private theorem hamCyclePerm_adj {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) {a b : Fin (2 * n + 3)}
    (hab : (SimpleGraph.cycleGraph (2 * n + 3)).Adj a b) :
    (Graph (hamInst n k bits)).Adj (hamCyclePerm n a) (hamCyclePerm n b) := by
  rw [graph_hamInst_adj hb]
  refine ⟨fun heq => hab.ne ((hamCyclePerm n).injective heq), ?_⟩
  rcases SimpleGraph.cycleGraph_adj.mp hab with h | h
  · have ha : a = b + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 b)
    rw [ha]
    rcases hamCyclePerm_step n b with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
  · have hb' : b = a + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 a)
    rw [hb']
    rcases hamCyclePerm_step n a with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

private theorem isHamiltonian_hamInst {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (Graph (hamInst n k bits)).IsHamiltonian := by
  let f : SimpleGraph.cycleGraph (2 * n + 3) →g Graph (hamInst n k bits) :=
    ⟨hamCyclePerm n, fun h => hamCyclePerm_adj hb h⟩
  exact ((SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle (2 * n)).map (f := f)
    (hamCyclePerm n).bijective).isHamiltonian

private theorem wellFormed_hamInst {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    WellFormed (hamInst n k bits) :=
  ⟨graphColoring_wellFormed_hamInst n k bits, by dsimp [hamInst]; omega,
    by dsimp [hamInst]; omega, by dsimp [hamInst]; omega, isHamiltonian_hamInst hb⟩

private theorem feasible_hamInst_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    CliqueHamiltonianFeasible (hamInst n k bits) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  let embLo : Fin n ↪ Fin (2 * n + 3) := Fin.castLEEmb (by omega)
  let embHi : Fin (n + 3) ↪ Fin (2 * n + 3) :=
    ⟨fun j => ⟨n + j.val, by omega⟩, fun a b h => Fin.ext (by simp at h; omega)⟩
  constructor
  · rintro ⟨S, hcard, hcl⟩
    dsimp only [hamInst] at hcard
    let S₁ := S.filter fun v : Fin (2 * n + 3) => v.val < n
    let S₂ := S.filter fun v : Fin (2 * n + 3) => ¬ (v.val < n)
    have hsplit : S₁.card + S₂.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := fun v => v.val < n)
    have hS₂_sub : S₂ ⊆ Finset.univ.map embHi := by
      intro v hv
      have hnv : ¬ v.val < n := (Finset.mem_filter.mp hv).2
      exact Finset.mem_map.mpr ⟨⟨v.val - n, by omega⟩, Finset.mem_univ _,
        Fin.ext (show n + (v.val - n) = v.val by omega)⟩
    have hS₂_le : S₂.card ≤ n + 3 := by
      calc S₂.card ≤ (Finset.univ.map embHi).card := Finset.card_le_card hS₂_sub
        _ = n + 3 := by simp
    let T : Finset (Fin n) := Finset.univ.filter fun u => embLo u ∈ S
    have hS₁_eq : T.map embLo = S₁ := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, T, S₁]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, u.isLt⟩
      · rintro ⟨hv, hlt⟩
        exact ⟨⟨v.val, hlt⟩, hv, Fin.ext rfl⟩
    have hT_card : k ≤ T.card := by
      have h1 : T.card = S₁.card := by rw [← hS₁_eq, Finset.card_map]
      omega
    obtain ⟨s, hsT, hsc⟩ := Finset.exists_subset_card_eq hT_card
    refine ⟨s, ?_, hsc⟩
    intro a ha b hb' hab
    have haS : embLo a ∈ S := (Finset.mem_filter.mp (hsT ha)).2
    have hbS : embLo b ∈ S := (Finset.mem_filter.mp (hsT hb')).2
    have hadj := (graph_hamInst_adj hb (embLo a) (embLo b)).mp
      (hcl haS hbS (embLo.injective.ne hab))
    refine ⟨hab, ?_⟩
    rcases hadj.2 with h1 | h2 | h3
    · exact absurd a.isLt (not_lt.mpr h1)
    · exact absurd b.isLt (not_lt.mpr h2)
    · exact h3
  · rintro ⟨s, hs⟩
    let S₁ := s.map embLo
    let S₂ := Finset.univ.map embHi
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp h2
      have hv : n + j.val = a.val := congrArg Fin.val hEq
      omega
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · dsimp only [hamInst]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        hs.card_eq, Finset.card_univ, Fintype.card_fin]
      omega
    · intro x hx y hy hxy
      rw [graph_hamInst_adj hb]
      refine ⟨hxy, ?_⟩
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · rcases Finset.mem_union.mp hy with hy₁ | hy₂
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hy₁
          have hab : a ≠ b := fun h => hxy (congrArg embLo h)
          exact Or.inr (Or.inr (hs.isClique ha hb' hab).2)
        · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy₂
          exact Or.inr (Or.inl (show n ≤ n + j.val by omega))
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx₂
        exact Or.inl (show n ≤ n + j.val by omega)

/- The reduction preserves the CLIQUE decision on every bitstring, including malformed encodings
and instances with `k > n`. -/
theorem cliqueDec_eq_cliqueHamiltonianDec (x : List Bool) :
    cliqueDec x = cliqueHamiltonianDec (cliqueToHam x) := by
  have hfalse : cliqueHamiltonianDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [cliqueToHam, hx, hfalse]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [cliqueToHam, hx]
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases h : bits.length = (pairs n).length ∧ k ≤ n
    · simp only [h, and_self, ↓reduceIte, cliqueHamiltonianDec, bitDecode_bitEncode,
        decide_eq_true_eq, true_and]
      exact (feasible_hamInst_iff h.1).symm.trans (and_iff_right (wellFormed_hamInst h.1 h.2)).symm
    · simp only [h, ↓reduceIte, hfalse, Bool.false_eq_true, iff_false, not_and]
      intro hlen ⟨s, hs⟩
      have hkn : k ≤ n := by
        calc k = s.card := hs.card_eq.symm
          _ ≤ Fintype.card (Fin n) := Finset.card_le_univ s
          _ = n := Fintype.card_fin n
      exact h ⟨hlen, hkn⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct
