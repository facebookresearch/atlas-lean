/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedConnectedPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to BALANCED CONNECTED PARTITION

`satDec_polyManyOneRed_balancedConnectedPartition` proves NP-hardness for the decision problem
with binary vertex weights and a binary bound. It does not assert hardness for unit weights.

## References

P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition,
2000), problem MAXIMUM BALANCED CONNECTED PARTITION;

J. Chlebíková, "Approximating the maximally balanced connected partition problem in graphs",
Information Processing Letters 60(5) (1996), 225-230, doi:10.1016/S0020-0190(96)00175-5
(NP-hard even for bipartite graphs with unit weights);

M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected
subgraphs", Discrete Applied Mathematics 10 (1985), 139-153,
doi:10.1016/0166-218X(85)90008-3 (Theorem 2.2 with `k = 2`: deciding whether a bipartite
graph on `n` vertices splits into two connected induced subgraphs of `n / 2` vertices each is
NP-complete).
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition

open BitstringEncoding ComplexityTheory Partition
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)

/-! ### The instance -/

-- Vertices `0` and `1` are the hubs, and vertex `i + 2` stands for the item `i < n`.
private def edges (n : ℕ) : List (ℕ × ℕ) :=
  (0, 1) :: (List.range n).flatMap fun i => [(0, i + 2), (1, i + 2)]

-- The instance for items of weights `ws` that should split into two halves of weight `t`.
private abbrev inst (t : ℕ) (ws : List ℕ) : BalancedConnectedPartitionInstance :=
  (ws.length + 2, edges ws.length, (t + 1) :: (t + 1) :: ws, t + 1 + t)

private theorem mem_edges {n a b : ℕ} : (a, b) ∈ edges n ↔ a < 2 ∧ a < b ∧ b < n + 2 := by
  simp only [edges, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨i, hi, h | h⟩) <;> omega
  · intro h
    by_cases hb : b = 1
    · exact .inl (by omega)
    · exact .inr ⟨b - 2, by omega, by omega⟩

private theorem nodup_edges (n : ℕ) : (edges n).Nodup := by
  rw [edges, List.nodup_cons, List.nodup_flatMap]
  refine ⟨by simp, fun i _ => by simp, List.nodup_range.imp fun h => ?_⟩
  simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) <;> simp [h]

private theorem hub_universal (t : ℕ) (ws : List ℕ) {h : Fin (ws.length + 2)} (hh : h.val < 2) :
    (Graph (inst t ws)).IsUniversal h := by
  intro v hv
  have hne : h.val ≠ v.val := fun e => hv (Fin.ext e)
  have hlt : v.val < ws.length + 2 := v.isLt
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hv, ?_⟩
  simp only [mem_edges]
  omega

private theorem wellFormed_inst (t : ℕ) (ws : List ℕ) : WellFormed (inst t ws) := by
  refine ⟨⟨nodup_edges _, ?_⟩, .of_isUniversal (hub_universal t ws (h := 0) Nat.two_pos), rfl,
    by simp⟩
  rintro ⟨a, b⟩ he
  simp only [mem_edges] at he ⊢
  omega

-- Every set of vertices that contains a hub induces a connected subgraph.
private theorem connected_induce (t : ℕ) {ws : List ℕ} {S : Finset (Fin (ws.length + 2))}
    {h : Fin (ws.length + 2)} (hh : h.val < 2) (hS : h ∈ S) :
    ((Graph (inst t ws)).induce (S : Set (Fin (ws.length + 2)))).Connected :=
  .of_isUniversal (v := ⟨h, hS⟩) fun _ hw => hub_universal t ws hh fun e => hw (Subtype.ext e)

/-! ### Correctness -/

-- The items whose vertices belong to a set of vertices.
private def items {n : ℕ} (S : Finset (Fin (n + 2))) : Finset (Fin n) := {i | i.succ.succ ∈ S}

private theorem weight_eq (t : ℕ) (ws : List ℕ) (S : Finset (Fin (ws.length + 2))) :
    ∑ v ∈ S, weight (inst t ws) v =
      (if 0 ∈ S then t + 1 else 0) + ((if 1 ∈ S then t + 1 else 0) + ∑ i ∈ items S, ws.get i) := by
  rw [items, Finset.sum_filter, ← Finset.sum_ite_mem_eq S, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [weight]

private theorem feasible_inst {t : ℕ} {ws : List ℕ} (hs : ws.sum ≤ 2 * t) :
    BalancedConnectedPartitionFeasible (inst t ws) ↔
      ws.sum = 2 * t ∧ ∃ s : List ℕ, s.Sublist ws ∧ s.sum = t := by
  classical
  have positions := List.exists_sublist_map_sum_eq_iff (List.finRange ws.length)
    (List.nodup_finRange _) ws.get t
  rw [List.map_get_finRange] at positions
  rw [positions]
  have total (S : Finset (Fin (ws.length + 2))) :
      ∑ v ∈ S, weight (inst t ws) v + ∑ v ∈ Sᶜ, weight (inst t ws) v = 2 * (t + 1) + ws.sum := by
    rw [Finset.sum_add_sum_compl, weight_eq]
    simp only [items, Finset.mem_univ, ↓reduceIte, Finset.filter_true, List.get_eq_getElem,
      Fin.sum_univ_getElem]
    omega
  constructor
  · rintro ⟨(S : Finset (Fin (ws.length + 2))), -, -, -, -, hK⟩
    obtain ⟨h₁, h₂⟩ : t + 1 + t ≤ ∑ v ∈ S, weight (inst t ws) v ∧
      t + 1 + t ≤ ∑ v ∈ Sᶜ, weight (inst t ws) v := le_min_iff.mp hK
    have hS := weight_eq t ws S
    have hi : ∑ i ∈ items S, ws.get i ≤ ws.sum := List.sum_getElem_le_sum ws _
    have ht := total S
    refine ⟨by omega, items S, by simp, ?_⟩
    split_ifs at hS <;> omega
  · rintro ⟨hW, T, -, hT⟩
    let S : Finset (Fin (ws.length + 2)) :=
      {v | (Fin.cons True (Fin.cons False (· ∈ T)) : Fin (ws.length + 2) → Prop) v}
    have h₀ : 0 ∈ S := by simp [S]
    have h₁ : 1 ∈ Sᶜ := by simp [S]
    have hi : items S = T := by ext i; simp [items, S]
    have hS := weight_eq t ws S
    rw [ite_eq_left h₀, ite_eq_right (Finset.mem_compl.mp h₁), hi, hT, zero_add] at hS
    have hSc : ∑ v ∈ Sᶜ, weight (inst t ws) v = t + 1 + t := by have := total S; omega
    exact ⟨S, ⟨0, h₀⟩, ⟨1, h₁⟩, connected_induce t Nat.two_pos h₀,
      connected_induce t Nat.one_lt_two h₁, le_min hS.ge hSc.ge⟩

/-! ### Writing the instance -/

-- The total and the doubled entries of a PARTITION instance. An undecodable string gets the
-- total `1` and no entries, for which `inst` is infeasible.
private def doubled (x : List Bool) : ℕ × List ℕ :=
  match bitDecode (α := List ℕ) x with
  | some as => (as.sum, as.map (· * 2))
  | none => (1, [])

private theorem polyDoubled : IsPolyTime doubled := by
  refine polyDecode (PolyTime.of_eq MembershipMachine.isPolyTime_reduceToSubsetSum fun x => ?_)
  unfold reduceToSubsetSum doubled
  cases bitDecode (α := List ℕ) x with
  | none => rfl
  | some as => exact (Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS _ _).symm

-- The number of items is given in unary, as the length of a bit string.
private theorem polyEdges : IsPolyTime fun u : List Bool => edges u.length := by
  have hj : IsPolyTime fun s : List Bool => (firstFrame s).length + 2 :=
    PolyTime.comp2 (polyFirstFrame.comp PolyTime.length) (PolyTime.const 2) PolyTime.natAdd
  have hrow : IsPolyTime fun s : List Bool =>
      [((0 : ℕ), (firstFrame s).length + 2), (1, (firstFrame s).length + 2)] :=
    PolyTime.comp2 (PolyTime.pair (PolyTime.const 0) hj) (PolyTime.comp2
      (PolyTime.pair (PolyTime.const 1) hj) (PolyTime.const []) PolyTime.cons) PolyTime.cons
  have hrows := polyFlatMapRange (n := List.length)
    (f := fun _ i => bitEncode [((0 : ℕ), i + 2), (1, i + 2)])
    (by simpa using polySize Polynomial.X) (hrow.comp polyEncode)
  refine polyDecode (PolyTime.of_eq
    (polyAppend (polyConst (bitEncode [((0 : ℕ), (1 : ℕ))])) hrows) fun u => ?_)
  simp only [edges, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_assoc, List.flatMap_nil,
    List.append_nil]

private theorem polyInst : IsPolyTime fun p : ℕ × List ℕ => inst p.1 p.2 := by
  have ht : IsPolyTime fun p : ℕ × List ℕ => p.1 + 1 :=
    PolyTime.comp2 PolyTime.fst (PolyTime.const 1) PolyTime.natAdd
  have hu : IsPolyTime fun p : ℕ × List ℕ => List.replicate p.2.length true :=
    PolyTime.snd.comp PolyTime.lengthU
  have hn : IsPolyTime fun p : ℕ × List ℕ => p.2.length + 2 := PolyTime.of_eq
    (PolyTime.comp2 (hu.comp PolyTime.length) (PolyTime.const 2) PolyTime.natAdd) fun p => by simp
  have he : IsPolyTime fun p : ℕ × List ℕ => edges p.2.length :=
    PolyTime.of_eq (hu.comp polyEdges) fun p => by simp
  have hw : IsPolyTime fun p : ℕ × List ℕ => (p.1 + 1) :: (p.1 + 1) :: p.2 :=
    PolyTime.comp2 ht (PolyTime.comp2 ht PolyTime.snd PolyTime.cons) PolyTime.cons
  exact PolyTime.pair hn (PolyTime.pair he (PolyTime.pair hw
    (PolyTime.comp2 ht PolyTime.fst PolyTime.natAdd)))

private theorem partitionDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed partitionDec balancedConnectedPartitionDec := by
  classical
  refine ⟨_, (polyDoubled.comp polyInst).comp polyEncode, fun x => ?_⟩
  simp only [Function.comp_apply, balancedConnectedPartitionDec, bitDecode_bitEncode, partitionDec,
    doubled, wellFormed_inst, true_and]
  cases bitDecode (α := List ℕ) x with
  | none =>
    symm
    simpa using (feasible_inst (t := 1) (ws := []) (by simp)).not.mpr (by simp)
  | some as =>
    have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [mul_comm] using List.sum_map_mul_right as id 2
    simp only [feasible_inst hsum.le, hsum, true_and, feasible_iff_doubled_sublist]

/-- **SAT reduces to BALANCED CONNECTED PARTITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM BALANCED CONNECTED PARTITION;
Chlebíková (1996); Dyer and Frieze (1985), Theorem 2.2. -/
public theorem satDec_polyManyOneRed_balancedConnectedPartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec balancedConnectedPartitionDec :=
  (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    partitionDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition
