/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeCost
import CSLibExt.Computability.Machines.RealExpRAM.ArrayProgram
import Domains.Biology.PopulationGenetics.RankedGeneTreeClusterTable
import Mathlib.Combinatorics.Colex
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Unranked gene tree probabilities on the unit-cost real RAM

For a dated species tree with `n` leaves and one ranked gene history, given as the input
`Cost.input`, this file shows that one program of the real RAM computes the probability of the
unranked topology of the history in at most `C R n⁵` instructions, where `R` is the number of
rankings of the topology and `C` is an absolute constant.

## Main results

* `unranked_unit_cost`: one program of `Cslib.Computability.RealExpRAM.run` computes the unranked
  probability within `C R n⁵` instructions, for all `n ≥ 2`, all dated species trees and all ranked
  gene histories.

## References

The program and its cost bound are derived here. For the motivating discussion of the rankings of an
unranked topology, see the section “Computing probabilities of unranked gene tree topologies” of the
following reference.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), “Computing probabilities of unranked gene tree topologies” (not read; unverified).
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Cslib.Computability Cslib.Computability.RealExpRAM.ArrayProgram

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

namespace UnrankedCost

local infixl:65 " ⊞ " => NatExpr.add
local infixl:65 " ⊟ " => NatExpr.sub
local infixl:70 " ⊠ " => NatExpr.mul
local infixr:30 " ;; " => Cmd.seq
local notation "var" => NatExpr.var
local notation "lit" => NatExpr.lit
local notation "∑'" => NatExpr.big true
local notation "∏'" => NatExpr.big false

/-! ### The program

Throughout, the variable `0` holds the number `n` of leaves, `x` is a node, `n + c` is the merger of
step `c`, and a set of mergers of the gene history is stored as a row of bits and as its mask, the
sum of `2 ^ c` over its steps `c`. -/

-- `aCur`: the names of the current lineages, while a history is decoded.
private abbrev aCur : ℕ := 0
-- `aSA` and `aSB`: the first and second children of the mergers of the species history.
private abbrev aSA : ℕ := 1
private abbrev aSB : ℕ := 2
-- `aGA` and `aGB`: the first and second children of the mergers of the gene history.
private abbrev aGA : ℕ := 3
private abbrev aGB : ℕ := 4
-- `aSL` and `aGL`: entry `x * n + j` is `1` if leaf `j` is below node `x` of the species history,
-- or of the gene history, and `0` otherwise.
private abbrev aSL : ℕ := 5
private abbrev aGL : ℕ := 6
-- `aCnt`: entry `0` is the number of child-closed sets listed so far.
private abbrev aCnt : ℕ := 7
-- `aHas`: entry `i * (2 * n) + x` is `1` if node `x` of the gene history is a leaf or a merger in
-- the `i`-th listed set, and `0` otherwise.
private abbrev aHas : ℕ := 8
-- `aMask`: entry `i` is the mask of the `i`-th listed set.
private abbrev aMask : ℕ := 9
-- `rInp`: the input, an array of real numbers like the next two.
private abbrev rInp : ℕ := 0
-- `rBorn`: the ages of the nodes of the species history.
private abbrev rBorn : ℕ := 1
-- `rTab`: entry `(μ * n + s) * (2 * n) + x` is the entry of `clusterTable` for the node `x`, `s`
-- mergers and the set with mask `μ`.
private abbrev rTab : ℕ := 2

/-- The natural number held by word `5 * i + c` of the input, for `i` the variable `1`, if it is at
most `n`. -/
private def posE (c : ℕ) : NatExpr :=
  ∑' 9 (var 0) (.le (var 9 ⊞ lit 1) rInp (lit 5 ⊠ var 1 ⊞ lit c))

/-- Decodes the merger of step `i`, for `i` the variable `1`, of the history whose merging positions
are in the words `5 * i + c` and `5 * i + c + 1` of the input: writes its children to the arrays `A`
and `B` and the leaves below it to the array `M`, and updates the names of the lineages. -/
private def decodeStep (c M A B : ℕ) : Cmd :=
  .setNat A (var 1) (.get aCur (posE c)) ;;
  .setNat B (var 1) (.get aCur (posE (c + 1))) ;;
  .loop 2 (var 0) (.setNat M ((var 0 ⊞ var 1) ⊠ var 0 ⊞ var 2)
    (.get M (.get A (var 1) ⊠ var 0 ⊞ var 2) ⊞ .get M (.get B (var 1) ⊠ var 0 ⊞ var 2))) ;;
  .setNat aCur (posE c) (var 0 ⊞ var 1) ;;
  .loop 2 (var 0) (.setNat aCur (var 2) (.get aCur (var 2 ⊞ (lit 1 ⊟ (posE (c + 1) ⊟ var 2)))))

/-- Decodes a whole history. -/
private def decode (c M A B : ℕ) : Cmd :=
  .loop 1 (var 0) (.setNat aCur (var 1) (var 1)) ;;
  .loop 1 (var 0) (.setNat M (var 1 ⊠ var 0 ⊞ var 1) (lit 1)) ;;
  .loop 1 (var 0 ⊟ lit 1) (decodeStep c M A B)

/-- The number of listed sets. -/
private def cntE : NatExpr := .get aCnt (lit 0)

/-- The index of the bit of node `x` in the row of the `i`-th listed set. -/
private def hasIx (i x : NatExpr) : NatExpr := i ⊠ (lit 2 ⊠ var 0) ⊞ x

/-- A power of `2`. -/
private def pow2 (x : NatExpr) : NatExpr := ∏' 12 x (lit 2)

/-- Appends to the list the `i`-th listed set with the step `c` added, if this set contains the
children of `n + c`, for `c` and `i` the variables `1` and `2`. The new row is written in any case,
and it is counted if both children are there. -/
private def addSet : Cmd :=
  .setNat aMask cntE (.get aMask (var 2) ⊞ pow2 (var 1)) ;;
  .loop 3 (lit 2 ⊠ var 0)
    (.setNat aHas (hasIx cntE (var 3)) (.get aHas (hasIx (var 2) (var 3)))) ;;
  .setNat aHas (hasIx cntE (var 0 ⊞ var 1)) (lit 1) ;;
  .setNat aCnt (lit 0) (cntE ⊞ .get aHas (hasIx (var 2) (.get aGA (var 1))) ⊠
    .get aHas (hasIx (var 2) (.get aGB (var 1))))

/-- Lists the child-closed sets of mergers of the gene history. -/
private def listSets : Cmd :=
  .loop 1 (var 0) (.setNat aHas (var 1) (lit 1)) ;;
  .setNat aCnt (lit 0) (lit 1) ;;
  .loop 1 (var 0 ⊟ lit 1) (.loop 2 cntE addSet)

/-- `1` if all genes below the merger `n + c` of the gene history are below node `x` of the species
history, and `0` otherwise. -/
private def insideE (c x : NatExpr) : NatExpr :=
  lit 1 ⊟ ∑' 13 (var 0)
    (.get aGL ((var 0 ⊞ c) ⊠ var 0 ⊞ var 13) ⊠ (lit 1 ⊟ .get aSL (x ⊠ var 0 ⊞ var 13)))

/-- The mask of the steps in the `i`-th listed set whose clusters are below node `x` of the species
history, for `i` the variable `2`. -/
private def maskE (x : NatExpr) : NatExpr :=
  ∑' 12 (var 0 ⊟ lit 1)
    (.get aHas (hasIx (var 2) (var 0 ⊞ var 12)) ⊠ pow2 (var 12) ⊠ insideE (var 12) x)

/-- The number of leaves below node `x` of the species history minus the number of steps in the
`i`-th listed set whose clusters are below `x`, for `i` the variable `2`. The value is at most `n`,
and the two outer differences make this evident. -/
private def leftE (x : NatExpr) : NatExpr :=
  var 0 ⊟ (var 0 ⊟ (∑' 12 (var 0) (.get aSL (x ⊠ var 0 ⊞ var 12)) ⊟
    ∑' 12 (var 0 ⊟ lit 1) (.get aHas (hasIx (var 2) (var 0 ⊞ var 12)) ⊠ insideE (var 12) x)))

/-- The index of the table entry for the node `x`, `t` mergers and the set with mask `μ`. -/
private def tabIx (μ t x : NatExpr) : NatExpr := (μ ⊠ var 0 ⊞ t) ⊠ (lit 2 ⊠ var 0) ⊞ x

/-- Tavaré's formula `tavareProb i j t`. -/
private def tavE (i j : NatExpr) (t : RealExpr) : RealExpr :=
  .big true 11 (i ⊟ j ⊞ lit 1) (.div
    (.mul (.mul (.mul (.mul
      (.exp (.sub (.nat (lit 0)) (.div (.mul
        (.nat ((j ⊞ var 11) ⊠ (j ⊞ var 11 ⊟ lit 1))) t) (.nat (lit 2)))))
      (.sub (.nat (lit 2 ⊠ (j ⊞ var 11))) (.nat (lit 1))))
      (.big false 12 (var 11) (.sub (.nat (lit 0)) (.nat (lit 1)))))
      (.nat (∏' 12 (j ⊞ var 11 ⊟ lit 1) (j ⊞ var 12))))
      (.nat (∏' 12 (j ⊞ var 11) (i ⊟ var 12))))
    (.nat (∏' 12 j (var 12 ⊞ lit 1) ⊠ ∏' 12 (var 11) (var 12 ⊞ lit 1) ⊠
      ∏' 12 (j ⊞ var 11) (i ⊞ var 12))))

/-- The value of `branchTopLaw` for a child `x` of the merger `n + i` of the species history and the
set with mask `μ`, at the top of the branch from `x` to `n + i`, for `i` the variable `1`; here `m`
is the number of lineages that the set leaves at `x`. -/
private def topE (x μ m : NatExpr) : RealExpr :=
  .big true 10 (var 0) (.mul
    (tavE (m ⊞ var 10) m (.sub (.get rInp (lit 5 ⊠ var 1 ⊞ lit 5)) (.get rBorn x)))
    (.get rTab (tabIx μ (var 10) x)))

/-- The table entry for the merger `n + i` of the species history, no merger above it and the `j`-th
listed set, for `i` and `j` the variables `1` and `2`. -/
private def startE : RealExpr :=
  .letNat 3 (maskE (.get aSA (var 1))) (.letNat 4 (maskE (.get aSB (var 1)))
    (.letNat 5 (leftE (.get aSA (var 1))) (.letNat 6 (leftE (.get aSB (var 1)))
      (.mul (.mul (.nat (lit 1 ⊟ (.get aMask (var 2) ⊟ (var 3 ⊞ var 4))))
        (topE (.get aSA (var 1)) (var 3) (var 5))) (topE (.get aSB (var 1)) (var 4) (var 6))))))

/-- The table entry for the merger `n + i` of the species history, `t + 1` mergers above it and the
`j`-th listed set, for `i`, `j` and `t` the variables `1`, `2` and `3`. -/
private def nextE : RealExpr :=
  .letNat 4 (leftE (var 0 ⊞ var 1)) (.div
    (.mul (.nat (lit 2)) (.big true 10 (var 0 ⊟ lit 1) (.mul
      (.nat (.get aHas (hasIx (var 2) (var 0 ⊞ var 10))))
      (.get rTab (tabIx (.get aMask (var 2) ⊟ pow2 (var 10)) (var 3) (var 0 ⊞ var 1))))))
    (.nat ((var 4 ⊞ lit 1) ⊠ var 4)))

/-- Fills the table, node by node and then by the number of mergers. -/
private def fillTable : Cmd :=
  .loop 1 (var 0) (.setReal rTab (var 1) (.nat (lit 1))) ;;
  .loop 1 (var 0 ⊟ lit 1) (
    .loop 2 cntE (.setReal rTab (tabIx (.get aMask (var 2)) (lit 0) (var 0 ⊞ var 1)) startE) ;;
    .loop 3 (var 0 ⊟ lit 1) (.loop 2 cntE
      (.setReal rTab (tabIx (.get aMask (var 2)) (var 3 ⊞ lit 1) (var 0 ⊞ var 1)) nextE)))

/-! ### Decoding a history -/

variable {n : ℕ}

/-- `1` if leaf `j` is below node `x` of the history `h`, and `0` otherwise. -/
private def bit (h : RankedHistory n) (x j : ℕ) : ℕ :=
  if hj : j < n then (if (⟨j, hj⟩ : Fin n) ∈ nodeCluster h x then 1 else 0) else 0

private theorem eval_posE {c i r : ℕ} {ρ : ℕ → ℕ} {s : Store} (h0 : ρ 0 = n) (h1 : ρ 1 = i)
    (hr : s.real rInp (5 * i + c) = r) (hrn : r ≤ n) : (posE c).eval s ρ = r := by
  have key : ∀ N, ∑ t ∈ range N, (if t + 1 ≤ r then 1 else 0) = min N r := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; split_ifs <;> omega
  simp only [posE, NatExpr.eval, bigOp, ite_true, h0, Function.update_self]
  rw [← min_eq_right hrn, ← key n]
  refine sum_congr rfl fun t _ => ?_
  rw [Function.update_of_ne (by decide), h1, hr]
  norm_cast

private theorem cost_posE_le {c : ℕ} {ρ : ℕ → ℕ} (s : Store) (h0 : ρ 0 = n) (hn : 1 ≤ n) :
    (posE c).cost s ρ ≤ 26 * n :=
  (NatExpr.cost_le (k := 1) hn (by simp [posE, NatExpr.depth])
    (by simp [posE, NatExpr.Bounded, NatExpr.eval, h0])).trans_eq (by rw [pow_one]; rfl)

-- The names of the lineages after one more merger, read from the old ones.
private theorem lineageNames_succ_getD (h : RankedHistory n) {i : ℕ} (hin : i < n - 1) (p : ℕ) :
    (lineageNames h (i + 1)).getD p 0 = if p + (1 - (mergeHi h i - p)) = mergeLo h i then n + i else
      (lineageNames h i).getD (p + (1 - (mergeHi h i - p))) 0 := by
  obtain ⟨h1, h2⟩ := mergeLo_lt_mergeHi h hin
  have hlen := length_lineageNames h hin.le
  rw [lineageNames, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx, List.getD_eq_getElem?_getD]
  by_cases hp' : p < mergeHi h i
  · rw [ite_eq_left hp', show p + (1 - (mergeHi h i - p)) = p by omega, List.getElem?_set]
    by_cases hpl : p = mergeLo h i
    · simp [hpl, show mergeLo h i < (lineageNames h i).length by omega]
    · simp [hpl, Ne.symm hpl]
  · rw [ite_eq_right hp', show p + (1 - (mergeHi h i - p)) = p + 1 by omega, List.getElem?_set]
    simp [show ¬ mergeLo h i = p + 1 by omega, show ¬ p + 1 = mergeLo h i by omega]

private theorem bit_leaf (h : RankedHistory n) {x j : ℕ} (hx : x < n) (hj : j < n) :
    bit h x j = if j = x then 1 else 0 := by
  simp [bit, hj, nodeCluster_leaf h hx]

private theorem bit_node (h : RankedHistory n) {i j : ℕ} (hin : i < n - 1) :
    bit h (n + i) j = bit h (fstChild h i) j + bit h (sndChild h i) j := by
  by_cases hj : j < n
  · simp only [bit, hj, dite_true, nodeCluster_merger h hin, mem_union]
    have hd := disjoint_left.1 (disjoint_nodeCluster_children h hin)
    by_cases h1 : (⟨j, hj⟩ : Fin n) ∈ nodeCluster h (fstChild h i)
    · simp [h1, hd h1]
    · simp [h1]
  · simp [bit, hj]

private theorem mul_add_inj {a b c d m : ℕ} (hc : c < m) (hd : d < m)
    (e : a * m + c = b * m + d) : a = b ∧ c = d := by
  have h1 : (a * m + c) / m = a := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
  have h2 : (b * m + d) / m = b := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, add_zero]
  have h3 : a = b := by rw [← h1, e, h2]
  subst h3
  omega

/-- The arrays hold the first `i` mergers of the history `h`: the names of the lineages, the
children of the mergers in `A` and `B`, and the leaves below the nodes in `M`. -/
private structure Decoded (h : RankedHistory n) (M A B i : ℕ) (s : Store) : Prop where
  cur : ∀ p < n - i, s.nat aCur p = (lineageNames h i).getD p 0
  kids : ∀ j < i, s.nat A j = fstChild h j ∧ s.nat B j = sndChild h j
  bits : ∀ x < n + i, ∀ j < n, s.nat M (x * n + j) = bit h x j

private theorem decodeStep_spec (h : RankedHistory n) {c M A B i : ℕ} (hn : 2 ≤ n)
    (hin : i < n - 1) {ρ : ℕ → ℕ} {s : Store}
    (hMA : M ≠ A) (hMB : M ≠ B) (hAB : A ≠ B) (hcM : aCur ≠ M) (hcA : aCur ≠ A) (hcB : aCur ≠ B)
    (h0 : ρ 0 = n) (h1 : ρ 1 = i) (hlo : s.real rInp (5 * i + c) = mergeLo h i)
    (hhi : s.real rInp (5 * i + (c + 1)) = mergeHi h i) (hs : Decoded h M A B i s) :
    (decodeStep c M A B).Spec ρ s (300 * n ^ 2) fun s' =>
      s'.real = s.real ∧ Decoded h M A B (i + 1) s' := by
  obtain ⟨hl1, hl2⟩ := mergeLo_lt_mergeHi h hin
  have hA := fstChild_lt h hin
  have hB := sndChild_lt h hin
  have hn2 : 2 * n ≤ n ^ 2 := by nlinarith
  have hposA : ∀ (s' : Store) (ρ' : ℕ → ℕ), s'.real = s.real → ρ' 0 = n → ρ' 1 = i →
      (posE c).eval s' ρ' = mergeLo h i := fun s' ρ' hr h0 h1 =>
    eval_posE h0 h1 (by rw [hr, hlo]) (by omega)
  have hposB : ∀ (s' : Store) (ρ' : ℕ → ℕ), s'.real = s.real → ρ' 0 = n → ρ' 1 = i →
      (posE (c + 1)).eval s' ρ' = mergeHi h i := fun s' ρ' hr h0 h1 =>
    eval_posE h0 h1 (by rw [hr, hhi]) (by omega)
  refine Cmd.Spec.mono (c := (26 * n + 13) + ((26 * n + 13) + ((1 + n * (48 + 3) + 3) +
    ((26 * n + 9) + (1 + n * (26 * n + 23 + 3) + 3))))) ?_ (by nlinarith) fun _ h => h
  -- The two children.
  refine Cmd.Spec.seq (Q := fun s' => s' = s.setNat A i (fstChild h i)) (.setNat ?_ ?_)
    fun s1 e1 => ?_
  · have := cost_posE_le (c := c) s h0 (by omega)
    simp only [NatExpr.cost]; omega
  · simp only [NatExpr.eval, h1, hposA s ρ rfl h0 h1, hs.cur _ (hl1.trans hl2), fstChild]
  refine Cmd.Spec.seq (Q := fun s' => s' = s1.setNat B i (sndChild h i)) (.setNat ?_ ?_)
    fun s2 e2 => ?_
  · have := cost_posE_le (c := c + 1) s1 h0 (by omega)
    simp only [NatExpr.cost]; omega
  · have : s1.nat aCur = s.nat aCur := by rw [e1, Store.setNat_nat_of_ne _ hcA]
    simp only [NatExpr.eval, h1, hposB s1 ρ (by rw [e1]; rfl) h0 h1, this, hs.cur _ hl2, sndChild]
  have hs2r : s2.real = s.real := by rw [e2, e1]; rfl
  have hs2 : ∀ b, b ≠ A → b ≠ B → s2.nat b = s.nat b := fun b h1 h2 => by
    rw [e2, e1, Store.setNat_nat_of_ne _ h2, Store.setNat_nat_of_ne _ h1]
  have hs2A : ∀ j < i + 1, s2.nat A j = fstChild h j := fun j hj => by
    rw [e2, e1, Store.setNat_nat_of_ne _ hAB, Store.setNat_nat_self]
    by_cases hji : j = i
    · rw [hji, Function.update_self]
    · rw [Function.update_of_ne hji, (hs.kids j (by omega)).1]
  have hs2B : ∀ j < i + 1, s2.nat B j = sndChild h j := fun j hj => by
    rw [e2, Store.setNat_nat_self]
    by_cases hji : j = i
    · rw [hji, Function.update_self]
    · rw [Function.update_of_ne hji, e1, Store.setNat_nat_of_ne _ hAB.symm,
        (hs.kids j (by omega)).2]
  -- The leaves below the new node.
  refine Cmd.Spec.seq (Cmd.Spec.loop_setNat (fun j => (n + i) * n + j) (bit h (n + i))
    (by simp [NatExpr.eval, h0]) (fun t _ u _ e => Nat.add_left_cancel e)
    fun t ht s' _ hf hw => ?_) fun s3 ⟨hr3, hf3, hM3, hM3'⟩ => ?_
  · have hread : ∀ x < n + i, s'.nat M (x * n + t) = bit h x t := fun x hx => by
      rw [hw _ fun u hu e => by have := (mul_add_inj (hu.trans ht) ht e).1; omega,
        hs2 M hMA hMB, hs.bits x hx t ht]
    simp [NatExpr.eval, NatExpr.cost, h0, h1, hf A hMA.symm, hf B hMB.symm,
      hs2A i (Nat.lt_succ_self i), hs2B i (Nat.lt_succ_self i), hread _ hA, hread _ hB,
      bit_node h hin]
  -- The list of the lineages.
  refine Cmd.Spec.seq (Q := fun s' => s' = s3.setNat aCur (mergeLo h i) (n + i)) (.setNat ?_ ?_)
    fun s4 e4 => ?_
  · have := cost_posE_le (c := c) s3 h0 (by omega)
    simp only [NatExpr.cost]; omega
  · simp only [NatExpr.eval, h0, h1, hposA s3 ρ (hr3.trans hs2r) h0 h1]
  have hs4r : s4.real = s.real := by rw [e4, ← hs2r, ← hr3]; rfl
  refine Cmd.Spec.mono (Cmd.Spec.loop_setNat (fun p => p)
    (fun p => s4.nat aCur (p + (1 - (mergeHi h i - p)))) (by simp [NatExpr.eval, h0])
    (fun t _ u _ e => e) fun t ht s' hr hf hw => ?_) le_rfl fun s5 ⟨hr5, hf5, hc5, _⟩ => ?_
  · have hcost := cost_posE_le (c := c + 1) (ρ := Function.update ρ 2 t) s' (by simp [h0])
      (by omega : 1 ≤ n)
    have hev := hposB s' (Function.update ρ 2 t) (hr.trans hs4r) (by simp [h0]) (by simp [h1])
    refine ⟨by simp [NatExpr.eval], ?_, ?_⟩
    · simp only [NatExpr.eval, Function.update_self, hev]
      exact hw _ fun u hu => by omega
    · simp only [NatExpr.cost]
      omega
  · refine ⟨hr5.trans hs4r, fun p hp => ?_, fun j hj => ?_, fun x hx j hj => ?_⟩
    · rw [hc5 p (by omega), lineageNames_succ_getD h hin, e4, Store.setNat_nat_self]
      split_ifs with hp'
      · rw [hp', Function.update_self]
      · rw [Function.update_of_ne hp', hf3 aCur hcM, hs2 aCur hcA hcB, hs.cur _ (by omega)]
    · have h4 : ∀ b, b ≠ aCur → b ≠ M → s5.nat b = s2.nat b := fun b hb hb' => by
        rw [hf5 b hb, e4, Store.setNat_nat_of_ne _ hb, hf3 b hb']
      rw [h4 A hcA.symm hMA.symm, h4 B hcB.symm hMB.symm]
      exact ⟨hs2A j hj, hs2B j hj⟩
    · have h4 : s5.nat M = s3.nat M := by
        rw [hf5 M hcM.symm, e4, Store.setNat_nat_of_ne _ hcM.symm]
      rw [h4]
      by_cases hxi : x = n + i
      · rw [hxi, hM3 j hj]
      · rw [hM3' _ fun t ht e => hxi (mul_add_inj ht hj e).1.symm, hs2 M hMA hMB,
          hs.bits x (by omega) j hj]

private theorem decode_spec (h : RankedHistory n) {c M A B : ℕ} (hn : 2 ≤ n) {ρ : ℕ → ℕ}
    {s : Store}
    (hMA : M ≠ A) (hMB : M ≠ B) (hAB : A ≠ B) (hcM : aCur ≠ M) (hcA : aCur ≠ A) (hcB : aCur ≠ B)
    (h0 : ρ 0 = n) (hlo : ∀ i < n - 1, s.real rInp (5 * i + c) = mergeLo h i)
    (hhi : ∀ i < n - 1, s.real rInp (5 * i + (c + 1)) = mergeHi h i) (hM : ∀ j, s.nat M j = 0) :
    (decode c M A B).Spec ρ s (400 * n ^ 3) fun s' =>
      (∀ i < n - 1, s'.nat A i = fstChild h i ∧ s'.nat B i = sndChild h i) ∧
        ∀ x < 2 * n - 1, ∀ j < n, s'.nat M (x * n + j) = bit h x j := by
  refine Cmd.Spec.mono (c := (1 + n * (8 + 3) + 3) + ((1 + n * (12 + 3) + 3) +
    ((1 + 1 + 3) + (n - 1) * (300 * n ^ 2 + 3) + 3))) ?_ ?_ fun _ h => h
  · refine Cmd.Spec.seq (Cmd.Spec.loop_setNat (fun t => t) (fun t => t) (by simp [NatExpr.eval, h0])
      (fun _ _ _ _ e => e) fun t _ s' _ _ _ => by simp [NatExpr.eval, NatExpr.cost])
      fun s1 ⟨hr1, hf1, hcur1, _⟩ => ?_
    refine Cmd.Spec.seq (Cmd.Spec.loop_setNat (fun t => t * n + t) (fun _ => 1)
      (by simp [NatExpr.eval, h0]) (fun t ht u hu e => (mul_add_inj ht hu e).1)
      fun t _ s' _ _ _ => by simp [NatExpr.eval, NatExpr.cost, h0])
      fun s2 ⟨hr2, hf2, hM2, hM2'⟩ => ?_
    refine Cmd.Spec.mono (Cmd.Spec.loop (N := n - 1) (c := 300 * n ^ 2)
      (fun i s' => s'.real = s.real ∧ Decoded h M A B i s') (by simp [NatExpr.eval, h0]) ?_ ?_)
      (by simp [NatExpr.cost]) fun s' ⟨_, h3⟩ => ⟨h3.kids, fun x hx => h3.bits x (by omega)⟩
    · refine ⟨hr2.trans hr1, fun p hp => ?_, fun j hj => absurd hj (Nat.not_lt_zero j),
        fun x hx j hj => ?_⟩
      · rw [hf2 aCur hcM, hcur1 p (by omega)]
        simp [lineageNames, show p < n by omega]
      · rw [bit_leaf h (by omega) hj]
        split_ifs with hjx
        · subst hjx
          exact hM2 j hj
        · rw [hM2' _ fun t ht e => hjx ?_, hf1 M hcM.symm, hM]
          obtain ⟨h1, h2⟩ := mul_add_inj ht hj e
          omega
    · intro i hi s' ⟨hr, hs'⟩
      refine Cmd.Spec.mono (decodeStep_spec h hn hi hMA hMB hAB hcM hcA hcB (by simp [h0])
        (by simp) (by rw [hr, hlo i hi]) (by rw [hr, hhi i hi]) hs') le_rfl
        fun s'' ⟨h1, h2⟩ => ⟨h1.trans hr, h2⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]
    nlinarith [sq_nonneg m, Nat.zero_le (m ^ 3)]

/-! ### Listing the child-closed sets -/

/-- The mask of a set of steps. -/
private def maskOf (J : Finset ℕ) : ℕ := ∑ c ∈ J, 2 ^ c

/-- `1` if node `x` of the gene history is a leaf or a merger in `J`, and `0` otherwise. -/
private def hasBit (n : ℕ) (J : Finset ℕ) (x : ℕ) : ℕ := if x < n ∨ x - n ∈ J then 1 else 0

/-- The sets of the list `L` that contain the children of the merger `n + c`, with `c` added. -/
private def extend (G : RankedHistory n) (c : ℕ) (L : List (Finset ℕ)) : List (Finset ℕ) :=
  (L.filter fun J => hasBit n J (fstChild G c) = 1 ∧ hasBit n J (sndChild G c) = 1).map (insert c)

/-- The child-closed sets of the first `c` steps, in the order of the program. -/
private def closedSets (G : RankedHistory n) : ℕ → List (Finset ℕ)
  | 0 => [∅]
  | c + 1 => closedSets G c ++ extend G c (closedSets G c)

variable {G : RankedHistory n}

private theorem hasBit_eq_one {J : Finset ℕ} {x : ℕ} : hasBit n J x = 1 ↔ (n ≤ x → x - n ∈ J) := by
  unfold hasBit
  split_ifs with h
  · exact ⟨fun _ hx => h.resolve_left (not_lt.2 hx), fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by norm_num), fun h' =>
      absurd ((lt_or_ge x n).imp_right h') h⟩

private theorem mem_closedSets {c : ℕ} (hc : c ≤ n - 1) {J : Finset ℕ} :
    J ∈ closedSets G c ↔ J ⊆ range c ∧ IsChildClosed G J := by
  induction c generalizing J with
  | zero =>
    simp only [closedSets, List.mem_singleton, range_zero, subset_empty]
    exact ⟨fun h => ⟨h, fun c hc => by simp [h] at hc⟩, fun h => h.1⟩
  | succ c ih =>
    have hA := fstChild_lt G (show c < n - 1 by omega)
    have hB := sndChild_lt G (show c < n - 1 by omega)
    simp only [closedSets, extend, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq, hasBit_eq_one, ih (by omega)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨K, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩)
      · exact ⟨h1.trans (range_subset_range.2 (Nat.le_succ c)), h2⟩
      · refine ⟨insert_subset (mem_range.2 (Nat.lt_succ_self c))
          (h1.trans (range_subset_range.2 (Nat.le_succ c))), fun d hd => ?_⟩
        rcases mem_insert.1 hd with rfl | hd
        · exact ⟨fun h => mem_insert_of_mem (h3 h), fun h => mem_insert_of_mem (h4 h)⟩
        · exact ⟨fun h => mem_insert_of_mem ((h2 d hd).1 h),
            fun h => mem_insert_of_mem ((h2 d hd).2 h)⟩
    · rintro ⟨h1, h2⟩
      have hsub : ∀ d ∈ J, d ≠ c → d < c := fun d hd hdc => by
        have := mem_range.1 (h1 hd); omega
      by_cases hcJ : c ∈ J
      · refine .inr ⟨J.erase c, ⟨⟨fun d hd => mem_range.2 (hsub d (mem_of_mem_erase hd)
          (ne_of_mem_erase hd)), fun d hd => ?_⟩, fun h => mem_erase.2 ⟨by omega, (h2 c hcJ).1 h⟩,
            fun h => mem_erase.2 ⟨by omega, (h2 c hcJ).2 h⟩⟩, insert_erase hcJ⟩
        have hdc := hsub d (mem_of_mem_erase hd) (ne_of_mem_erase hd)
        have hA := fstChild_lt G (show d < n - 1 by omega)
        have hB := sndChild_lt G (show d < n - 1 by omega)
        exact ⟨fun h => mem_erase.2 ⟨by omega, (h2 d (mem_of_mem_erase hd)).1 h⟩,
          fun h => mem_erase.2 ⟨by omega, (h2 d (mem_of_mem_erase hd)).2 h⟩⟩
      · exact .inl ⟨fun d hd => mem_range.2 (hsub d hd fun e => hcJ (e ▸ hd)), h2⟩

private theorem notMem_of_mem_closedSets {c : ℕ} (hc : c ≤ n - 1) {J : Finset ℕ}
    (hJ : J ∈ closedSets G c) : c ∉ J := fun h =>
  lt_irrefl _ (mem_range.1 (((mem_closedSets hc).1 hJ).1 h))

private theorem nodup_closedSets {c : ℕ} (hc : c ≤ n - 1) : (closedSets G c).Nodup := by
  induction c with
  | zero => exact List.nodup_singleton _
  | succ c ih =>
    have ih := ih (by omega)
    refine List.nodup_append.2 ⟨ih, ?_, fun J hJ K hK e => ?_⟩
    · refine List.Nodup.map_on (fun J hJ K hK e => ?_) (ih.filter _)
      have h1 := notMem_of_mem_closedSets (G := G) (by omega) (List.mem_filter.1 hJ).1
      have h2 := notMem_of_mem_closedSets (G := G) (by omega) (List.mem_filter.1 hK).1
      rw [← erase_insert h1, e, erase_insert h2]
    · obtain ⟨K', -, rfl⟩ := List.mem_map.1 hK
      exact notMem_of_mem_closedSets (by omega) hJ (e ▸ mem_insert_self _ _)

private theorem length_closedSets_le {c d : ℕ} (hcd : c ≤ d) :
    (closedSets G c).length ≤ (closedSets G d).length := by
  induction d, hcd using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => simp only [closedSets, List.length_append]; omega

private theorem length_closedSets_le_mul (hn : 2 ≤ n) :
    (closedSets G (n - 1)).length ≤ n * #(rankings n (topology G)) := by
  rw [← List.toFinset_card_of_nodup (nodup_closedSets le_rfl)]
  exact card_le_mul_card_rankings hn _ fun J hJ =>
    (mem_closedSets le_rfl).1 (List.mem_toFinset.1 hJ)

/-- The arrays hold the sets of the list `L`. -/
private structure Listed (n : ℕ) (L : List (Finset ℕ)) (s : Store) : Prop where
  cnt : s.nat aCnt 0 = L.length
  mask : ∀ i (hi : i < L.length), s.nat aMask i = maskOf L[i]
  bits : ∀ i (hi : i < L.length), ∀ x < 2 * n, s.nat aHas (i * (2 * n) + x) = hasBit n L[i] x

private theorem maskOf_insert {c : ℕ} {J : Finset ℕ} (hc : c ∉ J) :
    maskOf (insert c J) = maskOf J + 2 ^ c := by
  rw [maskOf, sum_insert hc, add_comm]; rfl

private theorem hasBit_insert {c x : ℕ} {J : Finset ℕ} : hasBit n (insert c J) x =
    if x = n + c then 1 else hasBit n J x := by
  unfold hasBit
  by_cases hx : x = n + c
  · simp [hx]
  · have : (x < n ∨ x - n ∈ insert c J) ↔ x < n ∨ x - n ∈ J := by
      rw [mem_insert]
      by_cases hxn : x < n
      · simp [hxn]
      · simp [hxn, show x - n ≠ c by omega]
    simp only [hx, this, ite_false]

private theorem hasBit_mul (J : Finset ℕ) (x y : ℕ) : hasBit n J x * hasBit n J y =
    if hasBit n J x = 1 ∧ hasBit n J y = 1 then 1 else 0 := by
  unfold hasBit
  split_ifs <;> simp_all

private theorem eval_pow2 {x : NatExpr} {ρ : ℕ → ℕ} {s : Store} :
    (pow2 x).eval s ρ = 2 ^ x.eval s ρ := by
  simp [pow2, NatExpr.eval, bigOp]

private theorem addSet_spec (hn : 2 ≤ n) {c i : ℕ} (hc : c < n - 1) {ρ : ℕ → ℕ} {s : Store}
    {L : List (Finset ℕ)} (hi : i < L.length) (h0 : ρ 0 = n) (h1 : ρ 1 = c) (h2 : ρ 2 = i)
    (hA : s.nat aGA c = fstChild G c) (hB : s.nat aGB c = sndChild G c) (hcJ : c ∉ L[i])
    (hL : Listed n L s) : addSet.Spec ρ s (200 * n) fun s' => s'.nat aGA = s.nat aGA ∧
      s'.nat aGB = s.nat aGB ∧ Listed n (L ++ extend G c [L[i]]) s' := by
  set J := L[i] with hJ
  have hAlt := fstChild_lt G hc
  have hBlt := sndChild_lt G hc
  have hpow : ∀ s' : Store, (pow2 (var 1)).cost s' ρ ≤ 5 * n + 6 := fun s' => by
    simp [pow2, NatExpr.cost, NatExpr.eval, h1]; omega
  refine Cmd.Spec.mono (c := (5 * n + 30) + ((3 + (2 * n) * (32 + 3) + 3) + (40 + 100))) ?_
    (by omega) fun _ h => h
  refine Cmd.Spec.seq (Q := fun s' => s' = s.setNat aMask L.length (maskOf (insert c J)))
    (.setNat ?_ ?_) fun s1 e1 => ?_
  · have := hpow s
    simp only [NatExpr.cost, cntE]; omega
  · simp only [NatExpr.eval, cntE, eval_pow2, h1, h2, hL.cnt, hL.mask i hi, maskOf_insert hcJ]
    rfl
  have hs1 : ∀ b, b ≠ aMask → s1.nat b = s.nat b := fun b hb => by
    rw [e1, Store.setNat_nat_of_ne _ hb]
  refine Cmd.Spec.seq (Cmd.Spec.loop_setNat (fun x => L.length * (2 * n) + x) (hasBit n J)
    (N := 2 * n) (by simp [NatExpr.eval, h0]) (fun t _ u _ e => Nat.add_left_cancel e)
    fun t ht s' _ hf hw => ?_) fun s2 ⟨_, hf2, hw2, hw2'⟩ => ?_
  · have hread : s'.nat aHas (i * (2 * n) + t) = hasBit n J t := by
      rw [hw _ fun u hu e => by have := (mul_add_inj (hu.trans ht) ht e).1; omega,
        hs1 _ (by decide), hL.bits i hi t ht]
    simp [NatExpr.eval, NatExpr.cost, hasIx, cntE, h0, h2, hf aCnt (by decide),
      hs1 aCnt (by decide), hL.cnt, hread]
  have hcnt2 : s2.nat aCnt 0 = L.length := by
    rw [hf2 _ (by decide), hs1 _ (by decide), hL.cnt]
  refine Cmd.Spec.seq (Q := fun s' => s' = s2.setNat aHas (L.length * (2 * n) + (n + c)) 1)
    (.setNat ?_ ?_) fun s3 e3 => ?_
  · simp [NatExpr.cost, hasIx, cntE]
  · simp only [NatExpr.eval, hasIx, cntE, h0, h1, hcnt2]
  have hs3 : ∀ b, b ≠ aMask → b ≠ aHas → s3.nat b = s.nat b := fun b hb hb' => by
    rw [e3, Store.setNat_nat_of_ne _ hb', hf2 b hb', hs1 b hb]
  have hold : ∀ j < L.length, ∀ x < 2 * n, s3.nat aHas (j * (2 * n) + x) =
      s.nat aHas (j * (2 * n) + x) := fun j hj x hx => by
    rw [e3, Store.setNat_nat_self, Function.update_of_ne fun e => by
        have := (mul_add_inj hx (by omega) e).1; omega,
      hw2' _ fun u hu e => by have := (mul_add_inj hu hx e).1; omega, hs1 _ (by decide)]
  refine Cmd.Spec.setNat ?_ ⟨?_, ?_, ?_⟩
  · simp [NatExpr.cost, hasIx, cntE]
  · rw [Store.setNat_nat_of_ne _ (by decide), hs3 _ (by decide) (by decide)]
  · rw [Store.setNat_nat_of_ne _ (by decide), hs3 _ (by decide) (by decide)]
  · have hval : (cntE ⊞ .get aHas (hasIx (var 2) (.get aGA (var 1))) ⊠
        .get aHas (hasIx (var 2) (.get aGB (var 1)))).eval s3 ρ =
          L.length + hasBit n J (fstChild G c) * hasBit n J (sndChild G c) := by
      simp only [NatExpr.eval, hasIx, cntE, h0, h1, h2, hs3 aCnt (by decide) (by decide), hL.cnt,
        hs3 aGA (by decide) (by decide), hs3 aGB (by decide) (by decide), hA, hB,
        hold i hi _ (show fstChild G c < 2 * n by omega),
        hold i hi _ (show sndChild G c < 2 * n by omega),
        hL.bits i hi _ (show fstChild G c < 2 * n by omega),
        hL.bits i hi _ (show sndChild G c < 2 * n by omega)]
      rfl
    have hext : extend G c [J] = if hasBit n J (fstChild G c) = 1 ∧ hasBit n J (sndChild G c) = 1
        then [insert c J] else [] := by
      unfold extend
      split_ifs with h <;> simp [h]
    rw [hval]
    have hlen : (L ++ extend G c [J]).length =
        L.length + hasBit n J (fstChild G c) * hasBit n J (sndChild G c) := by
      rw [hext, List.length_append, hasBit_mul]
      split_ifs <;> rfl
    have hnew : ∀ j (hj : j < (L ++ extend G c [J]).length), ¬ j < L.length →
        j = L.length ∧ (L ++ extend G c [J])[j] = insert c J := fun j hj hjL => by
      rw [List.getElem_append_right (by omega)]
      have hj' := hj
      simp only [hext, List.length_append] at hj' ⊢
      split_ifs at hj' ⊢ with h
      · simp only [List.length_singleton] at hj'
        obtain rfl : j = L.length := by omega
        exact ⟨rfl, by simp⟩
      · simp only [List.length_nil] at hj'; omega
    refine ⟨?_, fun j hj => ?_, fun j hj x hx => ?_⟩
    · rw [hlen, Store.setNat_nat_self, NatExpr.eval, Function.update_self]
    · rw [Store.setNat_nat_of_ne _ (by decide), e3, Store.setNat_nat_of_ne _ (by decide),
        hf2 _ (by decide), e1, Store.setNat_nat_self]
      by_cases hjL : j < L.length
      · rw [Function.update_of_ne hjL.ne, hL.mask j hjL, List.getElem_append_left hjL]
      · obtain ⟨rfl, e⟩ := hnew j hj hjL
        rw [Function.update_self, e]
    · rw [Store.setNat_nat_of_ne _ (by decide)]
      by_cases hjL : j < L.length
      · rw [hold j hjL x hx, hL.bits j hjL x hx, List.getElem_append_left hjL]
      · obtain ⟨rfl, e⟩ := hnew j hj hjL
        rw [e, hasBit_insert, e3, Store.setNat_nat_self]
        split_ifs with hxc
        · rw [hxc, Function.update_self]
        · rw [Function.update_of_ne fun e => hxc (Nat.add_left_cancel e), hw2 x hx]

private theorem extend_append (c : ℕ) (L L' : List (Finset ℕ)) :
    extend G c (L ++ L') = extend G c L ++ extend G c L' := by
  simp [extend]

private theorem length_closedSets_pos (c : ℕ) : 0 < (closedSets G c).length :=
  lt_of_lt_of_le (by simp [closedSets]) (length_closedSets_le (G := G) (Nat.zero_le c))

private theorem listSets_spec (hn : 2 ≤ n) {ρ : ℕ → ℕ} {s : Store} (h0 : ρ 0 = n)
    (hA : ∀ c < n - 1, s.nat aGA c = fstChild G c) (hB : ∀ c < n - 1, s.nat aGB c = sndChild G c)
    (hmask : ∀ j, s.nat aMask j = 0) (hhas : ∀ j, s.nat aHas j = 0) :
    listSets.Spec ρ s (300 * n ^ 2 * (closedSets G (n - 1)).length)
      (Listed n (closedSets G (n - 1))) := by
  set N := (closedSets G (n - 1)).length with hN
  have hNpos : 0 < N := length_closedSets_pos _
  refine Cmd.Spec.mono (c := (1 + n * (8 + 3) + 3) + (8 + (5 + (n - 1) * (7 + N * (200 * n + 3) + 3
    + 3) + 3))) ?_ ?_ fun _ h => h
  · refine Cmd.Spec.seq (Cmd.Spec.loop_setNat (fun t => t) (fun _ => 1) (by simp [NatExpr.eval, h0])
      (fun _ _ _ _ e => e) fun t _ s' _ _ _ => by simp [NatExpr.eval, NatExpr.cost])
      fun s1 ⟨_, hf1, hw1, hw1'⟩ => ?_
    refine Cmd.Spec.seq (Q := fun s' => s' = s1.setNat aCnt 0 1) (.setNat (by simp [NatExpr.cost])
      (by simp [NatExpr.eval])) fun s2 e2 => ?_
    have hs2 : ∀ b, b ≠ aCnt → s2.nat b = s1.nat b := fun b hb => by
      rw [e2, Store.setNat_nat_of_ne _ hb]
    refine Cmd.Spec.mono (Cmd.Spec.loop (N := n - 1) (c := 7 + N * (200 * n + 3) + 3)
      (fun c s' => s'.nat aGA = s.nat aGA ∧ s'.nat aGB = s.nat aGB ∧
        Listed n (closedSets G c) s') (by simp [NatExpr.eval, h0]) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_)
      (by simp [NatExpr.cost]) fun s' h => h.2.2
    · rw [hs2 _ (by decide), hf1 _ (by decide)]
    · rw [hs2 _ (by decide), hf1 _ (by decide)]
    · rw [e2, Store.setNat_nat_self, Function.update_self]
      rfl
    · intro i hi
      obtain rfl : i = 0 := by simpa [closedSets] using hi
      rw [hs2 _ (by decide), hf1 _ (by decide), hmask]
      simp [closedSets, maskOf]
    · intro i hi x _
      obtain rfl : i = 0 := by simpa [closedSets] using hi
      rw [hs2 _ (by decide), zero_mul, zero_add]
      by_cases hxn : x < n
      · rw [hw1 x hxn]
        simp [hasBit, hxn]
      · rw [hw1' x fun t ht e => hxn (e ▸ ht), hhas]
        simp [hasBit, hxn, closedSets]
    · rintro c hc s' ⟨h1, h2, h3⟩
      have hNc : (closedSets G c).length ≤ N := length_closedSets_le hc.le
      set L := closedSets G c with hL
      refine Cmd.Spec.mono (Cmd.Spec.loop (N := L.length) (c := 200 * n)
        (fun i s'' => s''.nat aGA = s.nat aGA ∧ s''.nat aGB = s.nat aGB ∧
          Listed n (L ++ extend G c (L.take i)) s'') (by simp [cntE, NatExpr.eval, h3.cnt])
        ⟨h1, h2, by simpa [extend] using h3⟩ ?_) ?_ fun s'' ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
      · rintro i hi s'' ⟨g1, g2, g3⟩
        have hi' : i < (L ++ extend G c (L.take i)).length := by
          rw [List.length_append]; omega
        have hget : (L ++ extend G c (L.take i))[i] = L[i] := List.getElem_append_left hi
        refine Cmd.Spec.mono (addSet_spec (G := G) hn hc hi' (by simp [h0]) (by simp) (by simp)
          (by rw [g1, hA c hc]) (by rw [g2, hB c hc]) ?_ g3) le_rfl
          fun s3 ⟨k1, k2, k3⟩ => ⟨k1.trans g1, k2.trans g2, ?_⟩
        · rw [hget]
          exact notMem_of_mem_closedSets hc.le (List.getElem_mem hi)
        · rw [hget, List.append_assoc, ← extend_append] at k3
          rwa [List.take_succ_eq_append_getElem hi]
      · simp only [NatExpr.cost, cntE]
        have := Nat.mul_le_mul_right (200 * n + 3) hNc
        omega
      · rwa [List.take_length] at h3
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, hM]
    nlinarith [Nat.zero_le (m * M), Nat.zero_le (m ^ 2 * M), Nat.zero_le (m ^ 2)]

/-! ### Values of the expressions -/

/-- The expression `e` has the value `w` for all values of the variables that agree with `ρ` on the
variables below `10`. -/
private def Fixed (s : Store) (ρ : ℕ → ℕ) (e : NatExpr) (w : ℕ) : Prop :=
  ∀ ρ' : ℕ → ℕ, (∀ y < 10, ρ' y = ρ y) → e.eval s ρ' = w

private theorem Fixed.update {s : Store} {ρ : ℕ → ℕ} {e : NatExpr} {w : ℕ} (h : Fixed s ρ e w)
    {y : ℕ} (hy : 10 ≤ y) (a : ℕ) : Fixed s (Function.update ρ y a) e w := fun ρ' h' =>
  h ρ' fun z hz => by rw [h' z hz, Function.update_of_ne (by omega)]

private theorem Fixed.eval {s : Store} {ρ : ℕ → ℕ} {e : NatExpr} {w : ℕ} (h : Fixed s ρ e w) :
    e.eval s ρ = w := h ρ fun _ _ => rfl

private theorem eval_tavE {i j : NatExpr} {t : RealExpr} {s : Store} {ρ : ℕ → ℕ} {i' j' : ℕ}
    {t' : ℝ}
    (hi : ∀ a b, i.eval s (Function.update (Function.update ρ 11 a) 12 b) = i')
    (hi0 : i.eval s ρ = i') (hj : Fixed s ρ j j')
    (ht : ∀ a, t.eval s (Function.update ρ 11 a) = t') (hij : j' ≤ i') :
    (tavE i j t).eval s ρ = tavareProb i' j' t' := by
  have hj0 := hj.eval
  have hj1 := fun a => (hj.update (y := 11) (by decide) a).eval
  have hj2 := fun a b => ((hj.update (y := 11) (by decide) a).update (y := 12) (by decide) b).eval
  rw [tavareProb, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [tavE, RealExpr.eval, NatExpr.eval, hi, hi0, hj0, hj1, hj2, ht, bigOp, ite_true,
    Function.update_self]
  rw [show i' - j' + 1 = i' + 1 - j' by omega]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.ascFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.ascFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
    Nat.factorial_eq_prod_range_add_one, Nat.add_sub_cancel_left]
  have h1 : (((j' + a) * (j' + a - 1) : ℕ) : ℝ) =
      ((j' + a : ℕ) : ℝ) * (((j' + a : ℕ) : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos (j' + a) with h | h
    · simp [h]
    · rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one]
  simp only [Bool.false_eq_true, ite_false, prod_const, card_range]
  rw [h1]
  push_cast
  ring_nf

/-- The arrays hold what the program computes before the table. -/
private structure Ready (S : DatedTree n) (G : RankedHistory n) (s : Store) : Prop where
  age : ∀ i < n - 1, s.real rInp (5 * i + 5) = mergerAge S i
  born : ∀ x < 2 * n - 1, s.real rBorn x = nodeAge S x
  kids : ∀ i < n - 1, s.nat aSA i = fstChild S.history i ∧ s.nat aSB i = sndChild S.history i
  sBits : ∀ x < 2 * n - 1, ∀ j < n, s.nat aSL (x * n + j) = bit S.history x j
  gBits : ∀ x < 2 * n - 1, ∀ j < n, s.nat aGL (x * n + j) = bit G x j
  sets : Listed n (closedSets G (n - 1)) s

variable {S : DatedTree n}

private theorem Ready.congr {s s' : Store} (h : Ready S G s) (h1 : s'.nat = s.nat)
    (h2 : ∀ b, b ≠ rTab → s'.real b = s.real b) : Ready S G s' where
  age := by rw [h2 _ (by decide)]; exact h.age
  born := by rw [h2 _ (by decide)]; exact h.born
  kids := by rw [h1]; exact h.kids
  sBits := by rw [h1]; exact h.sBits
  gBits := by rw [h1]; exact h.gBits
  sets := ⟨by rw [h1]; exact h.sets.cnt, by rw [h1]; exact h.sets.mask,
    by rw [h1]; exact h.sets.bits⟩

private theorem sum_bit (h : RankedHistory n) (x : ℕ) :
    ∑ j ∈ range n, bit h x j = #(nodeCluster h x) := by
  rw [Finset.sum_range]
  simp [bit]

private theorem sum_bit_eq_zero_iff (h h' : RankedHistory n) (x y : ℕ) :
    ∑ j ∈ range n, bit h x j * (1 - bit h' y j) = 0 ↔ nodeCluster h x ⊆ nodeCluster h' y := by
  rw [sum_eq_zero_iff]
  constructor
  · intro H a ha
    have := H a (mem_range.2 a.2)
    by_contra ha'
    simp [bit, ha, ha'] at this
  · intro H j hj
    have hj := mem_range.1 hj
    by_cases hx : (⟨j, hj⟩ : Fin n) ∈ nodeCluster h x
    · simp [bit, hj, H hx]
    · simp [bit, hj, hx]

private theorem eval_insideE {s : Store} (hs : Ready S G s) {ρ : ℕ → ℕ} {c x : NatExpr} {c' x' : ℕ}
    (h0 : ρ 0 = n) (hc : ∀ a, c.eval s (Function.update ρ 13 a) = c') (hcn : c' < n - 1)
    (hx : ∀ a, x.eval s (Function.update ρ 13 a) = x') (hxn : x' < 2 * n - 1) :
    (insideE c x).eval s ρ =
      if nodeCluster G (n + c') ⊆ nodeCluster S.history x' then 1 else 0 := by
  have : (insideE c x).eval s ρ =
      1 - ∑ j ∈ range n, bit G (n + c') j * (1 - bit S.history x' j) := by
    simp only [insideE, NatExpr.eval, bigOp, ite_true, h0, hc, hx, Function.update_self,
      Function.update_of_ne (show (0 : ℕ) ≠ 13 by decide)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [hs.gBits _ (by omega) j hj, hs.sBits _ hxn j hj]
  rw [this]
  have key := sum_bit_eq_zero_iff G S.history (n + c') x'
  split_ifs with h
  · rw [key.2 h]
  · have := mt key.1 h
    omega

/-- The steps in `J` whose clusters are below node `x` of the species history. -/
private abbrev below (S : DatedTree n) (G : RankedHistory n) (x : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.filter fun c => nodeCluster G (n + c) ⊆ nodeCluster S.history x

private theorem eval_sumE {s : Store} (hs : Ready S G s) {ρ : ℕ → ℕ} {x : NatExpr} {x' i : ℕ}
    (h0 : ρ 0 = n) (h2 : ρ 2 = i) (hi : i < (closedSets G (n - 1)).length) (hx : Fixed s ρ x x')
    (hxn : x' < 2 * n - 1) :
    (maskE x).eval s ρ = maskOf (below S G x' (closedSets G (n - 1))[i]) ∧
      (leftE x).eval s ρ =
        #(nodeCluster S.history x') - #(below S G x' (closedSets G (n - 1))[i]) := by
  set J := (closedSets G (n - 1))[i] with hJ
  have hJr : J ⊆ range (n - 1) := ((mem_closedSets le_rfl).1 (List.getElem_mem hi)).1
  have hin : ∀ c < n - 1, (insideE (var 12) x).eval s (Function.update ρ 12 c) =
      if nodeCluster G (n + c) ⊆ nodeCluster S.history x' then 1 else 0 := fun c hc =>
    eval_insideE hs (by simp [h0]) (fun a => by simp [NatExpr.eval]) hc
      (fun a => ((hx.update (by decide) c).update (by decide) a).eval) hxn
  have hbit : ∀ c < n - 1, s.nat aHas (i * (2 * n) + (n + c)) = if c ∈ J then 1 else 0 :=
    fun c hc => by
      rw [hs.sets.bits i hi _ (by omega)]
      simp [hasBit]; rfl
  have hsum : ∀ f : ℕ → ℕ, ∑ c ∈ range (n - 1), (if c ∈ J then 1 else 0) * f c *
      (if nodeCluster G (n + c) ⊆ nodeCluster S.history x' then 1 else 0) =
        ∑ c ∈ below S G x' J, f c := by
    intro f
    have h := sum_ite_mem (range (n - 1)) J fun c =>
      if nodeCluster G (n + c) ⊆ nodeCluster S.history x' then f c else 0
    rw [inter_eq_right.2 hJr] at h
    rw [below, sum_filter, ← h]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  constructor
  · simp only [maskE, NatExpr.eval, bigOp, ite_true, hasIx, h0, h2, eval_pow2, Function.update_self,
      Function.update_of_ne (show (0 : ℕ) ≠ 12 by decide),
      Function.update_of_ne (show (2 : ℕ) ≠ 12 by decide)]
    rw [maskOf, ← hsum]
    refine sum_congr rfl fun c hc => ?_
    have hc := mem_range.1 hc
    rw [hin c hc, hbit c hc]
  · have hsize : ∑ j ∈ range n, s.nat aSL (x' * n + j) = #(nodeCluster S.history x') := by
      rw [← sum_bit]
      exact sum_congr rfl fun j hj => hs.sBits _ hxn j (mem_range.1 hj)
    have hcount : ∑ c ∈ range (n - 1), s.nat aHas (i * (2 * n) + (n + c)) *
        (insideE (var 12) x).eval s (Function.update ρ 12 c) = #(below S G x' J) := by
      rw [card_eq_sum_ones, ← hsum]
      refine sum_congr rfl fun c hc => ?_
      have hc := mem_range.1 hc
      rw [hin c hc, hbit c hc, mul_one]
    have hle : #(nodeCluster S.history x') ≤ n := by
      simpa using card_le_univ (nodeCluster S.history x')
    simp only [leftE, NatExpr.eval, bigOp, ite_true, hasIx, h0, h2, Function.update_self,
      Function.update_of_ne (show (0 : ℕ) ≠ 12 by decide),
      Function.update_of_ne (show (2 : ℕ) ≠ 12 by decide),
      fun a => (hx.update (y := 12) (by decide) a).eval]
    rw [hsize, hcount]
    omega

/-- The index of the table entry for the node `x`, `t` mergers and the set with mask `μ`. -/
private def ix (n μ t x : ℕ) : ℕ := (μ * n + t) * (2 * n) + x

private theorem ix_inj {μ t x μ' t' x' : ℕ} (ht : t < n) (ht' : t' < n) (hx : x < 2 * n)
    (hx' : x' < 2 * n) (e : ix n μ t x = ix n μ' t' x') : μ = μ' ∧ t = t' ∧ x = x' := by
  obtain ⟨h1, h2⟩ := mul_add_inj hx hx' e
  obtain ⟨h3, h4⟩ := mul_add_inj ht ht' h1
  exact ⟨h3, h4, h2⟩

variable {hp : 0 < n}

private theorem eval_topE {s : Store} (hs : Ready S G s) {ρ : ℕ → ℕ} {x μ m : NatExpr} {i x' : ℕ}
    {K : Finset ℕ} (h0 : ρ 0 = n) (h1 : ρ 1 = i) (hin : i < n - 1) (hx : Fixed s ρ x x')
    (hxn : x' < 2 * n - 1) (hμ : Fixed s ρ μ (maskOf K))
    (hm : Fixed s ρ m (#(nodeCluster S.history x') - #K))
    (htab : ∀ t < n, s.real rTab (ix n (maskOf K) t x') = clusterTable S hp G x' t K) :
    (topE x μ m).eval s ρ = branchTopLaw S hp G x' (mergerAge S i - nodeAge S x') K := by
  simp only [topE, RealExpr.eval, NatExpr.eval, bigOp, ite_true, h0, branchTopLaw]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  have e : ∀ {e : NatExpr} {w a}, Fixed s ρ e w → Fixed s (Function.update ρ 10 a) e w :=
    fun h => h.update (by decide) _
  rw [eval_tavE (i' := #(nodeCluster S.history x') - #K + t) (fun a b => ?_) ?_ (e hm) (fun a => ?_)
    (Nat.le_add_right _ _)]
  · congr 1
    simp only [tabIx, NatExpr.eval, (e hx).eval, (e hμ).eval, Function.update_self,
      Function.update_of_ne (show (0 : ℕ) ≠ 10 by decide), h0]
    exact htab t ht
  · simp only [NatExpr.eval, (e hm).eval, Function.update_self]
  · simp only [NatExpr.eval,
      (((e hm).update (y := 11) (by decide) a).update (y := 12) (by decide) b).eval]
    simp
  · simp only [RealExpr.eval, NatExpr.eval, ((e hx).update (y := 11) (by decide) a).eval]
    simp [h1, hs.age i hin, hs.born x' hxn]

private theorem maskOf_union {J K : Finset ℕ} (h : Disjoint J K) :
    maskOf (J ∪ K) = maskOf J + maskOf K :=
  sum_union h

private theorem eval_startE {s : Store} (hs : Ready S G s) {ρ : ℕ → ℕ} {i j : ℕ} (h0 : ρ 0 = n)
    (h1 : ρ 1 = i) (h2 : ρ 2 = j) (hin : i < n - 1) (hj : j < (closedSets G (n - 1)).length)
    (htab : ∀ x < n + i, ∀ t < n, ∀ K ⊆ range (n - 1),
      (∀ c ∈ K, nodeCluster G (n + c) ⊆ nodeCluster S.history x) →
        s.real rTab (ix n (maskOf K) t x) = clusterTable S hp G x t K) :
    startE.eval s ρ = clusterTable S hp G (n + i) 0 (closedSets G (n - 1))[j] := by
  set J := (closedSets G (n - 1))[j] with hJ
  have hJr : J ⊆ range (n - 1) := ((mem_closedSets le_rfl).1 (List.getElem_mem hj)).1
  have hA := fstChild_lt S.history hin
  have hB := sndChild_lt S.history hin
  have hd := disjoint_nodeCluster_children S.history hin
  obtain ⟨hkA, hkB⟩ := hs.kids i hin
  rw [clusterTable_merger_zero S hp hin hJr]
  dsimp only
  generalize fstChild S.history i = a at hA hd hkA ⊢
  generalize sndChild S.history i = b at hB hd hkB ⊢
  change _ = if below S G a J ∪ below S G b J = J then _ else _
  have hsub : ∀ x, below S G x J ⊆ range (n - 1) := fun x => (filter_subset _ _).trans hJr
  have hxA : ∀ ρ' : ℕ → ℕ, ρ' 1 = i → Fixed s ρ' (.get aSA (var 1)) a := fun ρ' h' ρ'' h'' => by
    simp only [NatExpr.eval, h'' 1 (by decide), h', hkA]
  have hxB : ∀ ρ' : ℕ → ℕ, ρ' 1 = i → Fixed s ρ' (.get aSB (var 1)) b := fun ρ' h' ρ'' h'' => by
    simp only [NatExpr.eval, h'' 1 (by decide), h', hkB]
  -- The variables `3` to `6`.
  simp only [startE, RealExpr.eval]
  rw [(eval_sumE hs h0 h2 hj (hxA ρ h1) (by omega)).1, ← hJ]
  rw [(eval_sumE hs (ρ := Function.update ρ 3 _) (by simp [h0]) (by simp [h2]) hj
    (hxB _ (by simp [h1])) (by omega)).1, ← hJ]
  rw [(eval_sumE hs (ρ := Function.update (Function.update ρ 3 _) 4 _) (by simp [h0])
    (by simp [h2]) hj (hxA _ (by simp [h1])) (by omega)).2, ← hJ]
  rw [(eval_sumE hs (ρ := Function.update (Function.update (Function.update ρ 3 _) 4 _) 5 _)
    (by simp [h0]) (by simp [h2]) hj (hxB _ (by simp [h1])) (by omega)).2, ← hJ]
  set ρ' := Function.update (Function.update (Function.update (Function.update ρ
    3 (maskOf (below S G a J))) 4 (maskOf (below S G b J)))
    5 (#(nodeCluster S.history a) - #(below S G a J)))
    6 (#(nodeCluster S.history b) - #(below S G b J)) with hρ'
  have hv : ∀ y < 10, Fixed s ρ' (var y) (ρ' y) := fun y hy ρ'' h'' => by
    simp only [NatExpr.eval, h'' y hy]
  -- The two branches.
  rw [eval_topE (hp := hp) (K := below S G a J) hs (by simp [hρ', h0])
    (by simp [hρ', h1]) hin (hxA _ (by simp [hρ', h1])) (by omega)
    (by simpa [hρ'] using hv 3 (by decide)) (by simpa [hρ'] using hv 5 (by decide))
    fun t ht => htab _ hA t ht _ (hsub _) fun c hc => (mem_filter.1 hc).2]
  rw [eval_topE (hp := hp) (K := below S G b J) hs (by simp [hρ', h0])
    (by simp [hρ', h1]) hin (hxB _ (by simp [hρ', h1])) (by omega)
    (by simpa [hρ'] using hv 4 (by decide)) (by simpa [hρ'] using hv 6 (by decide))
    fun t ht => htab _ hB t ht _ (hsub _) fun c hc => (mem_filter.1 hc).2]
  -- The test that every step in `J` is below one of the two children.
  have hdis : Disjoint (below S G a J) (below S G b J) := by
    refine disjoint_left.2 fun c hc hc' => ?_
    have hcn := mem_range.1 (hJr (mem_filter.1 hc).1)
    obtain ⟨y, hy⟩ := nodeCluster_nonempty G (x := n + c) (by omega)
    exact disjoint_left.1 hd ((mem_filter.1 hc).2 hy) ((mem_filter.1 hc').2 hy)
  have hflag : (lit 1 ⊟ (.get aMask (var 2) ⊟ (var 3 ⊞ var 4))).eval s ρ' =
      if below S G a J ∪ below S G b J = J then 1 else 0 := by
    have e : (lit 1 ⊟ (.get aMask (var 2) ⊟ (var 3 ⊞ var 4))).eval s ρ' =
        1 - (maskOf J - maskOf (below S G a J ∪ below S G b J)) := by
      rw [maskOf_union hdis]
      simp only [NatExpr.eval, hρ']
      simp [h2, hs.sets.mask j hj, ← hJ]
    rw [e]
    split_ifs with h
    · rw [h]; omega
    · have hss : below S G a J ∪ below S G b J ⊂ J := Finset.ssubset_iff_subset_ne.2
        ⟨union_subset (filter_subset _ _) (filter_subset _ _), h⟩
      obtain ⟨c, hc, hc'⟩ := exists_of_ssubset hss
      have : maskOf (below S G a J ∪ below S G b J) < maskOf J :=
        sum_lt_sum_of_subset hss.subset hc hc' (Nat.two_pow_pos c) fun _ _ _ => Nat.zero_le _
      omega
  rw [hflag]
  split_ifs <;> simp

private theorem eval_nextE {s : Store} (hs : Ready S G s) {ρ : ℕ → ℕ} {i j t : ℕ} (h0 : ρ 0 = n)
    (h1 : ρ 1 = i) (h2 : ρ 2 = j) (h3 : ρ 3 = t) (hin : i < n - 1)
    (hj : j < (closedSets G (n - 1)).length)
    (hz : ∀ c ∈ (closedSets G (n - 1))[j], nodeCluster G (n + c) ⊆ nodeCluster S.history (n + i))
    (htab : ∀ K ⊆ range (n - 1), (∀ c ∈ K, nodeCluster G (n + c) ⊆ nodeCluster S.history (n + i)) →
      s.real rTab (ix n (maskOf K) t (n + i)) = clusterTable S hp G (n + i) t K) :
    nextE.eval s ρ = clusterTable S hp G (n + i) (t + 1) (closedSets G (n - 1))[j] := by
  set J := (closedSets G (n - 1))[j] with hJ
  obtain ⟨hJr, hcl⟩ := (mem_closedSets le_rfl).1 (List.getElem_mem hj)
  rw [← hJ] at hJr hcl
  have hx : Fixed s ρ (var 0 ⊞ var 1) (n + i) := fun ρ' h' => by
    simp only [NatExpr.eval, h' 0 (by decide), h' 1 (by decide), h0, h1]
  have hbelow : below S G (n + i) J = J := filter_true_of_mem hz
  simp only [nextE, RealExpr.eval]
  rw [(eval_sumE hs h0 h2 hj hx (by omega)).2, ← hJ, hbelow]
  set m := #(nodeCluster S.history (n + i)) - #J with hm
  have hsum : bigOp true ((var 0 ⊟ lit 1).eval s (Function.update ρ 4 m)) (fun c =>
      ((NatExpr.get aHas (hasIx (var 2) (var 0 ⊞ var 10))).eval s
        (Function.update (Function.update ρ 4 m) 10 c) : ℝ) *
      s.real rTab ((tabIx (.get aMask (var 2) ⊟ pow2 (var 10)) (var 3) (var 0 ⊞ var 1)).eval s
        (Function.update (Function.update ρ 4 m) 10 c))) =
      ∑ c ∈ J, clusterTable S hp G (n + i) t (J.erase c) := by
    have h := sum_ite_mem (range (n - 1)) J fun c => clusterTable S hp G (n + i) t (J.erase c)
    rw [inter_eq_right.2 hJr] at h
    rw [← h]
    simp only [bigOp, ite_true, NatExpr.eval, tabIx, hasIx, eval_pow2]
    simp only [ne_eq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, not_false_eq_true,
      Function.update_of_ne, Nat.reduceEqDiff, Function.update_self, h0, h1, h2, h3,
      hs.sets.mask j hj, ← hJ]
    refine sum_congr rfl fun c hc => ?_
    have hc := mem_range.1 hc
    rw [hs.sets.bits j hj _ (by omega), ← hJ]
    by_cases hcJ : c ∈ J
    · have he : maskOf J - 2 ^ c = maskOf (J.erase c) := by
        rw [maskOf, ← sum_erase_add _ _ hcJ, Nat.add_sub_cancel]; rfl
      rw [he, ite_eq_left hcJ]
      have := htab (J.erase c) ((erase_subset _ _).trans hJr) fun c' hc' =>
        hz c' (mem_of_mem_erase hc')
      rw [ix] at this
      rw [this]
      simp [hasBit, hcJ]
    · rw [ite_eq_right hcJ]
      simp [hasBit, hcJ]
  rw [hsum, clusterTable_merger_succ S hp hin t hJr hcl hz, ← hm]
  simp only [NatExpr.eval, Function.update_self]
  rw [Nat.cast_choose_two]
  push_cast
  rw [add_sub_cancel_right, div_div_eq_mul_div, mul_comm (2 : ℝ)]

private theorem cost_startE_le (s : Store) {ρ : ℕ → ℕ} (hn : 1 ≤ n) (h0 : ρ 0 = n) :
    startE.cost s ρ ≤ 1000 * (2 * n) ^ 3 := by
  refine (RealExpr.cost_le (M := 2 * n) (k := 3) (by omega) (by decide) ?_).trans
    (Nat.mul_le_mul_right _ (by decide))
  simp only [startE, topE, tavE, maskE, leftE, insideE, pow2, hasIx, tabIx, RealExpr.Bounded,
    NatExpr.Bounded, NatExpr.eval, ne_eq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    not_false_eq_true, Function.update_of_ne, Nat.reduceEqDiff, Function.update_self, h0]
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first | trivial | omega

private theorem cost_nextE_le (s : Store) {ρ : ℕ → ℕ} (hn : 1 ≤ n) (h0 : ρ 0 = n) :
    nextE.cost s ρ ≤ 1000 * (2 * n) ^ 2 := by
  refine (RealExpr.cost_le (M := 2 * n) (k := 2) (by omega) (by decide) ?_).trans
    (Nat.mul_le_mul_right _ (by decide))
  simp only [nextE, leftE, insideE, pow2, hasIx, tabIx, RealExpr.Bounded, NatExpr.Bounded,
    NatExpr.eval, ne_eq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, not_false_eq_true,
    Function.update_of_ne, Nat.reduceEqDiff, Function.update_self, h0]
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first | trivial | omega

private theorem maskOf_injective : Function.Injective maskOf := Finset.geomSum_injective le_rfl

/-- The array `rTab` holds the entries of the table for the node `x`, `t` mergers and all sets of
steps whose clusters are below `x`. -/
private def Filled (S : DatedTree n) (hp : 0 < n) (G : RankedHistory n) (x t : ℕ) (s : Store) :
    Prop :=
  ∀ K ⊆ range (n - 1), (∀ c ∈ K, nodeCluster G (n + c) ⊆ nodeCluster S.history x) →
    s.real rTab (ix n (maskOf K) t x) = clusterTable S hp G x t K

-- One pass over the listed sets, for a fixed node and a fixed number of mergers.
private theorem layer_spec {T : NatExpr} {w : RealExpr} {ρ : ℕ → ℕ} {s : Store} {i t c : ℕ}
    (hn : 2 ≤ n) (h0 : ρ 0 = n) (h1 : ρ 1 = i) (hin : i < n - 1) (ht : t < n) (hs : Ready S G s)
    (hT : ∀ (s' : Store) (j : ℕ), T.eval s' (Function.update ρ 2 j) = t)
    (hzero : ∀ μ, s.real rTab (ix n μ t (n + i)) = 0)
    (hw : ∀ s' : Store, Ready S G s' →
      (∀ μ t' x, t' < n → x < 2 * n → (t' ≠ t ∨ x ≠ n + i) →
        s'.real rTab (ix n μ t' x) = s.real rTab (ix n μ t' x)) →
      ∀ j (hj : j < (closedSets G (n - 1)).length),
        ((∀ c ∈ (closedSets G (n - 1))[j], nodeCluster G (n + c) ⊆ nodeCluster S.history (n + i)) →
          w.eval s' (Function.update ρ 2 j) =
            clusterTable S hp G (n + i) t (closedSets G (n - 1))[j]) ∧
          T.cost s' (Function.update ρ 2 j) + w.cost s' (Function.update ρ 2 j) + 40 ≤ c) :
    (Cmd.loop 2 cntE (.setReal rTab (tabIx (.get aMask (var 2)) T (var 0 ⊞ var 1)) w)).Spec ρ s
      ((closedSets G (n - 1)).length * (c + 3) + 10) fun s' =>
        Ready S G s' ∧ Filled S hp G (n + i) t s' ∧
          ∀ μ t' x, t' < n → x < 2 * n → (t' ≠ t ∨ x ≠ n + i) →
            s'.real rTab (ix n μ t' x) = s.real rTab (ix n μ t' x) := by
  set L := closedSets G (n - 1) with hL
  have hnd : L.Nodup := nodup_closedSets le_rfl
  have hne : ∀ μ μ' t' x, t' < n → x < 2 * n → (t' ≠ t ∨ x ≠ n + i) →
      ix n μ t (n + i) ≠ ix n μ' t' x := fun μ μ' t' x ht' hx h e => by
    have := ix_inj ht ht' (by omega) hx e
    omega
  refine Cmd.Spec.mono (Cmd.Spec.loop_setReal (N := L.length) (c := c)
    (fun j => ix n (maskOf (L.getD j ∅)) t (n + i))
    (fun j => ∀ c ∈ L.getD j ∅, nodeCluster G (n + c) ⊆ nodeCluster S.history (n + i))
    (fun j => clusterTable S hp G (n + i) t (L.getD j ∅)) ?_ (fun j hj u hu e => ?_)
    fun j hj s' hnat hreal hold => ?_) ?_ fun s' ⟨h1', h2', h3', h4'⟩ => ?_
  · simp only [cntE, NatExpr.eval, hs.sets.cnt, hL]
  · have e := maskOf_injective (ix_inj ht ht (by omega) (by omega) e).1
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hu] at e
    exact (hnd.getElem_inj_iff).1 e
  · have hs' : Ready S G s' := hs.congr hnat hreal
    obtain ⟨hv, hc⟩ := hw s' hs'
      (fun μ t' x ht' hx h => hold _ fun u _ => hne _ _ _ _ ht' hx h) j hj
    rw [List.getD_eq_getElem _ _ hj]
    refine ⟨?_, hv, ?_⟩
    · simp only [tabIx, NatExpr.eval, hT, ne_eq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        not_false_eq_true, Function.update_of_ne, Function.update_self, h0, h1,
        hs'.sets.mask j hj, ix, hL]
    · simp only [tabIx, NatExpr.cost]
      omega
  · simp only [cntE, NatExpr.cost]
    omega
  · refine ⟨hs.congr h1' h2', fun K hK hz => ?_, fun μ t' x ht' hx h =>
      h4' _ fun u _ => hne _ _ _ _ ht' hx h⟩
    by_cases hcl : IsChildClosed G K
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_closedSets le_rfl).2 ⟨hK, hcl⟩)
      have := h3' j hj
      rw [List.getD_eq_getElem _ _ hj] at this
      exact this hz
    · rw [clusterTable_merger_eq_zero S hp hin t hK hcl, h4' _ fun j hj e => hcl ?_, hzero]
      have e := maskOf_injective (ix_inj ht ht (by omega) (by omega) e).1
      rw [List.getD_eq_getElem _ _ hj] at e
      rw [← e]
      exact ((mem_closedSets le_rfl).1 (List.getElem_mem hj)).2

private theorem clusterTable_leaf {x t : ℕ} {K : Finset ℕ} (hx : x < n) (hK : K ⊆ range (n - 1))
    (hz : ∀ c ∈ K, nodeCluster G (n + c) ⊆ nodeCluster S.history x) :
    K = ∅ ∧ clusterTable S hp G x t K = if t = 0 then 1 else 0 := by
  obtain rfl : K = ∅ := eq_empty_of_forall_notMem fun c hc => by
    have h1 := one_lt_card_nodeCluster G (mem_range.1 (hK hc))
    have h2 := card_le_card (hz c hc)
    rw [nodeCluster_leaf _ hx, card_singleton] at h2
    omega
  simp [clusterTable, hx]

private theorem fillTable_spec (hp : 0 < n) (hn : 2 ≤ n) {ρ : ℕ → ℕ} {s : Store} (h0 : ρ 0 = n)
    (hs : Ready S G s) (hz : ∀ j, s.real rTab j = 0) :
    fillTable.Spec ρ s (13000 * n ^ 4 * (closedSets G (n - 1)).length) fun s' =>
      ∀ t < n, Filled S hp G (n + (n - 2)) t s' := by
  set N := (closedSets G (n - 1)).length with hN
  have hNpos : 0 < N := length_closedSets_pos _
  refine Cmd.Spec.mono (c := (1 + n * (8 + 3) + 3) + (5 + (n - 1) *
    ((N * ((8000 * n ^ 3 + 41) + 3) + 10) + (5 + (n - 1) *
      ((N * ((4000 * n ^ 2 + 43) + 3) + 10) + 3) + 3) + 3) + 3)) ?_ ?_ fun _ h => h
  · refine Cmd.Spec.seq (Cmd.Spec.loop_setReal (fun x => x) (fun _ => True) (fun _ => 1)
      (by simp [NatExpr.eval, h0]) (fun _ _ _ _ e => e) fun t _ s' _ _ _ => by
        simp [NatExpr.eval, NatExpr.cost, RealExpr.eval, RealExpr.cost])
      fun s1 ⟨hnat, hreal, hw1, hw1'⟩ => ?_
    have hs1 : Ready S G s1 := hs.congr hnat hreal
    refine Cmd.Spec.mono (Cmd.Spec.loop (N := n - 1)
      (c := (N * ((8000 * n ^ 3 + 41) + 3) + 10) + (5 + (n - 1) *
        ((N * ((4000 * n ^ 2 + 43) + 3) + 10) + 3) + 3))
      (fun i s' => Ready S G s' ∧ (∀ x < n + i, ∀ t < n, Filled S hp G x t s') ∧
        ∀ μ t x, t < n → x < 2 * n → n + i ≤ x → s'.real rTab (ix n μ t x) = 0)
      (by simp [NatExpr.eval, h0]) ⟨hs1, ?_, ?_⟩ ?_) (by simp [NatExpr.cost])
      fun s' h => h.2.1 _ (by omega)
    · intro x hx t ht K hK hzK
      rw [add_zero] at hx
      obtain ⟨rfl, e⟩ := clusterTable_leaf (hp := hp) (t := t) hx hK hzK
      rw [e]
      have h' : ix n (maskOf ∅) t x = t * (2 * n) + x := by simp [ix, maskOf]
      rw [h']
      split_ifs with h
      · subst h
        rw [zero_mul, zero_add, hw1 x hx trivial]
      · rw [hw1' _ fun u hu e => ?_, hz]
        have : 1 * (2 * n) ≤ t * (2 * n) := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero h)
        omega
    · intro μ t x _ _ hx
      rw [hw1' _ fun u hu e => ?_, hz]
      rw [ix] at e
      omega
    · rintro i hi s2 ⟨hs2, htab, hzero⟩
      refine Cmd.Spec.seq (layer_spec (hp := hp) (t := 0) (c := 8000 * n ^ 3 + 41) hn
        (by simp [h0]) (by simp) hi (by omega) hs2 (fun _ _ => rfl)
        (fun μ => hzero μ 0 _ (by omega) (by omega) le_rfl)
        fun s' hs' hold j hj => ⟨fun _ => ?_, ?_⟩) fun s3 ⟨hs3, htab0, hold3⟩ => ?_
      · refine eval_startE (hp := hp) hs' (by simp [h0]) (by simp) (by simp) hi hj
          fun x hx t ht K hK hzK => ?_
        rw [hold _ _ _ ht (by omega) (.inr (by omega))]
        exact htab x hx t ht K hK hzK
      · have := cost_startE_le s' (n := n)
          (ρ := Function.update (Function.update ρ 1 i) 2 j) (by omega) (by simp [h0])
        have e : 1000 * (2 * n) ^ 3 = 8000 * n ^ 3 := by ring
        simp only [NatExpr.cost]
        omega
      refine Cmd.Spec.mono (Cmd.Spec.loop (N := n - 1)
        (c := N * ((4000 * n ^ 2 + 43) + 3) + 10)
        (fun t s' => Ready S G s' ∧ (∀ x < n + i, ∀ t < n, Filled S hp G x t s') ∧
          (∀ t' ≤ t, Filled S hp G (n + i) t' s') ∧
          ∀ μ t' x, t' < n → x < 2 * n → (n + i < x ∨ x = n + i ∧ t < t') →
            s'.real rTab (ix n μ t' x) = 0) (by simp [NatExpr.eval, h0]) ⟨hs3, ?_, ?_, ?_⟩ ?_)
        (by simp [NatExpr.cost]) fun s' ⟨g1, g2, g3, g4⟩ => ⟨g1, ?_, ?_⟩
      · intro x hx t ht K hK hzK
        rw [hold3 _ _ _ ht (by omega) (.inr (by omega))]
        exact htab x hx t ht K hK hzK
      · intro t' ht'
        obtain rfl : t' = 0 := by omega
        exact htab0
      · intro μ t' x ht' hx h
        rw [hold3 _ _ _ ht' hx (by omega)]
        exact hzero _ _ _ ht' hx (by omega)
      · rintro t ht s4 ⟨g1, g2, g3, g4⟩
        refine Cmd.Spec.mono (layer_spec (hp := hp) (t := t + 1) (c := 4000 * n ^ 2 + 43) hn
          (by simp [h0]) (by simp) hi (by omega) g1 (fun _ _ => by simp [NatExpr.eval])
          (fun μ => g4 μ _ _ (by omega) (by omega) (.inr ⟨rfl, Nat.lt_succ_self t⟩))
          fun s' hs' hold j hj => ⟨fun hzJ => ?_, ?_⟩) le_rfl
          fun s5 ⟨k1, k2, k3⟩ => ⟨k1, ?_, ?_, ?_⟩
        · refine eval_nextE (hp := hp) hs' (by simp [h0]) (by simp) (by simp) (by simp) hi hj hzJ
            fun K hK hzK => ?_
          rw [hold _ _ _ (by omega) (by omega) (.inl (by omega))]
          exact g3 t le_rfl K hK hzK
        · have := cost_nextE_le s' (n := n)
            (ρ := Function.update (Function.update (Function.update ρ 1 i) 3 t) 2 j)
            (by omega) (by simp [h0])
          have e : 1000 * (2 * n) ^ 2 = 4000 * n ^ 2 := by ring
          simp only [NatExpr.cost]
          omega
        · intro x hx t' ht' K hK hzK
          rw [k3 _ _ _ ht' (by omega) (.inr (by omega))]
          exact g2 x hx t' ht' K hK hzK
        · intro t' ht' K hK hzK
          by_cases e : t' = t + 1
          · rw [e]; exact k2 K hK hzK
          · rw [k3 _ _ _ (by omega) (by omega) (.inl e)]
            exact g3 t' (by omega) K hK hzK
        · intro μ t' x ht' hx h
          rw [k3 _ _ _ ht' hx (by omega)]
          exact g4 _ _ _ ht' hx (by omega)
      · intro x hx t ht
        by_cases e : x = n + i
        · rw [e]; exact g3 t (by omega)
        · exact g2 x (by omega) t ht
      · intro μ t' x ht' hx h
        exact g4 _ _ _ ht' hx (.inl (by omega))
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, hM]
    nlinarith [Nat.zero_le (m * M), Nat.zero_le (m ^ 2 * M), Nat.zero_le (m ^ 2),
      Nat.zero_le (m ^ 3 * M), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4 * M), Nat.zero_le (m ^ 4)]

/-! ### The whole program -/

/-- The program: it decodes the species history and the gene history, lists the child-closed sets of
mergers of the gene history, computes the ages of the nodes of the species history, and fills the
table. -/
private def program : Cmd :=
  decode 1 aSL aSA aSB ;; decode 3 aGL aGA aGB ;; listSets ;;
  .loop 1 (var 0 ⊟ lit 1) (.setReal rBorn (var 0 ⊞ var 1) (.get rInp (lit 5 ⊠ var 1 ⊞ lit 5))) ;;
  fillTable

/-- The sum over `s < n` of the table entries for the last node of the species history, `s` mergers
and the set of all steps of the gene history. -/
private def answerE : RealExpr :=
  .letNat 1 (∑' 11 (var 0 ⊟ lit 1) (pow2 (var 11)))
    (.big true 10 (var 0) (.get rTab (tabIx (var 1) (var 10) (var 0 ⊞ (var 0 ⊟ lit 2)))))

private theorem input_block (S : DatedTree n) (G : RankedHistory n) {i : ℕ} (hin : i < n - 1) :
    Cost.input S G (5 * i + 1) = mergeLo S.history i ∧
      Cost.input S G (5 * i + 2) = mergeHi S.history i ∧
        Cost.input S G (5 * i + 3) = mergeLo G i ∧ Cost.input S G (5 * i + 4) = mergeHi G i ∧
          Cost.input S G (5 * i + 5) = mergerAge S i := by
  have e : ∀ {r : ℕ} (hr : (5 * i + r) / 5 < n - 1), r < 5 →
      (⟨(5 * i + r) / 5, hr⟩ : Fin (n - 1)) = ⟨i, hin⟩ := fun _ hr => Fin.ext (by simp only; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Cost.input, show 5 * i / 5 < n - 1 by omega, show 5 * i % 5 = 0 by omega, hin,
      dite_true, mergeLo, pairLo]
    exact congrArg (fun j => (((S.history j).1.map Fin.valEmbedding).min.getD 0 : ℝ))
      (e (r := 0) (by omega) (by decide))
  · simp only [Cost.input, show (5 * i + 1) / 5 < n - 1 by omega,
      show (5 * i + 1) % 5 = 1 by omega, hin, dite_true, mergeHi, pairHi]
    exact congrArg (fun j => (((S.history j).1.map Fin.valEmbedding).max.getD 0 : ℝ))
      (e (r := 1) (by omega) (by decide))
  · simp only [Cost.input, show (5 * i + 2) / 5 < n - 1 by omega,
      show (5 * i + 2) % 5 = 2 by omega, hin, dite_true, mergeLo, pairLo]
    exact congrArg (fun j => (((G j).1.map Fin.valEmbedding).min.getD 0 : ℝ))
      (e (r := 2) (by omega) (by decide))
  · simp only [Cost.input, show (5 * i + 3) / 5 < n - 1 by omega,
      show (5 * i + 3) % 5 = 3 by omega, hin, dite_true, mergeHi, pairHi]
    exact congrArg (fun j => (((G j).1.map Fin.valEmbedding).max.getD 0 : ℝ))
      (e (r := 3) (by omega) (by decide))
  · simp only [Cost.input, show (5 * i + 4) / 5 < n - 1 by omega,
      show (5 * i + 4) % 5 = 4 by omega, hin, dite_true, mergerAge]
    exact congrArg S.age (e (r := 4) (by omega) (by decide))

private theorem input_eq_zero (S : DatedTree n) (G : RankedHistory n) {w : ℕ} (hw : 5 * n < w) :
    Cost.input S G w = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, w = a + 1 := ⟨w - 1, by omega⟩
  rw [Cost.input, dite_eq_right (by omega)]

private theorem program_spec (hp : 0 < n) (hn : 2 ≤ n) {ρ : ℕ → ℕ} (h0 : ρ 0 = n) :
    program.Spec ρ (.ofInput (Cost.input S G)) (15000 * n ^ 4 * (closedSets G (n - 1)).length)
      fun s' => ∀ t < n, Filled S hp G (n + (n - 2)) t s' := by
  set N := (closedSets G (n - 1)).length with hN
  have hNpos : 0 < N := length_closedSets_pos _
  set s : Store := .ofInput (Cost.input S G) with hs
  have hsn : ∀ a j, s.nat a j = 0 := fun a j => rfl
  have hsr : s.real rInp = Cost.input S G := by simp [hs, Store.ofInput]
  have hsr' : ∀ b, b ≠ rInp → ∀ j, s.real b j = 0 := fun b hb j => by
    simp [hs, Store.ofInput, hb]
  refine Cmd.Spec.mono (c := 400 * n ^ 3 + (400 * n ^ 3 + (300 * n ^ 2 * N +
    ((5 + (n - 1) * (20 + 3) + 3) + 13000 * n ^ 4 * N)))) ?_ ?_ fun _ h => h
  · refine Cmd.Spec.seq (decode_spec S.history (c := 1) (M := aSL) (A := aSA) (B := aSB) hn
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
      (fun i hin => by rw [hsr]; exact (input_block S G hin).1)
      (fun i hin => by rw [hsr]; exact (input_block S G hin).2.1) fun j => hsn _ j).frame
      fun s1 ⟨⟨hk1, hb1⟩, hf1, hr1⟩ => ?_
    refine Cmd.Spec.seq (decode_spec G (c := 3) (M := aGL) (A := aGA) (B := aGB) hn
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
      (fun i hin => by rw [hr1 _ (by decide), hsr]; exact (input_block S G hin).2.2.1)
      (fun i hin => by rw [hr1 _ (by decide), hsr]; exact (input_block S G hin).2.2.2.1)
      fun j => by rw [hf1 _ (by decide)]; exact hsn _ j).frame fun s2 ⟨⟨hk2, hb2⟩, hf2, hr2⟩ => ?_
    refine Cmd.Spec.seq (listSets_spec (G := G) hn h0 (fun c hc => (hk2 c hc).1)
      (fun c hc => (hk2 c hc).2)
      (fun j => by rw [hf2 _ (by decide), hf1 _ (by decide)]; exact hsn _ j)
      fun j => by rw [hf2 _ (by decide), hf1 _ (by decide)]; exact hsn _ j).frame
      fun s3 ⟨hL3, hf3, hr3⟩ => ?_
    have hr : ∀ b, s3.real b = s.real b := fun b => by
      rw [hr3 b (by simp [listSets, addSet, Cmd.realTargets]),
        hr2 b (by simp [decode, decodeStep, Cmd.realTargets]),
        hr1 b (by simp [decode, decodeStep, Cmd.realTargets])]
    refine Cmd.Spec.seq (Cmd.Spec.mono (Cmd.Spec.loop_setReal (N := n - 1) (c := 20)
      (fun i => n + i) (fun _ => True) (fun i => mergerAge S i) (by simp [NatExpr.eval, h0])
      (fun _ _ _ _ e => Nat.add_left_cancel e) fun i hin s' _ hreal _ =>
        ⟨by simp [NatExpr.eval, h0], fun _ => ?_, by simp [NatExpr.cost, RealExpr.cost]⟩)
      (by simp [NatExpr.cost]) fun _ h => h) fun s4 ⟨hn4, hr4, hw4, hw4'⟩ => ?_
    · simp only [RealExpr.eval, NatExpr.eval, Function.update_self]
      rw [hreal _ (by decide), hr, hsr]
      exact (input_block S G hin).2.2.2.2
    refine fillTable_spec hp hn h0 ⟨fun i hin => ?_, fun x hx => ?_, fun i hin => ?_,
      fun x hx j hj => ?_, fun x hx j hj => ?_, ⟨?_, ?_, ?_⟩⟩ fun j => ?_
    · rw [hr4 _ (by decide), hr, hsr]
      exact (input_block S G hin).2.2.2.2
    · unfold nodeAge
      split_ifs with hxn
      · rw [hw4' x fun t _ e => by omega, hr]
        exact hsr' _ (by decide) x
      · have := hw4 (x - n) (by omega) trivial
        rwa [Nat.add_sub_of_le (not_lt.1 hxn)] at this
    · rw [hn4, hf3 _ (by decide), hf2 _ (by decide), hf3 _ (by decide), hf2 _ (by decide)]
      exact hk1 i hin
    · rw [hn4, hf3 _ (by decide), hf2 _ (by decide)]
      exact hb1 x hx j hj
    · rw [hn4, hf3 _ (by decide)]
      exact hb2 x hx j hj
    · rw [hn4]; exact hL3.cnt
    · rw [hn4]; exact hL3.mask
    · rw [hn4]; exact hL3.bits
    · rw [hr4 _ (by decide), hr]
      exact hsr' _ (by decide) j
  · have h1 : n ^ 3 * 1 ≤ n ^ 4 * N :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide)) hNpos
    have h2 : n ^ 2 * N ≤ n ^ 4 * N :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
    have h3 : n * 1 ≤ n ^ 4 * N := Nat.mul_le_mul (Nat.le_self_pow (by decide) n) hNpos
    rw [mul_assoc 300, mul_assoc 13000, mul_assoc 15000]
    omega

private theorem cost_answerE_le (s : Store) {ρ : ℕ → ℕ} (hn : 1 ≤ n) (h0 : ρ 0 = n) :
    answerE.cost s ρ ≤ 100 * (2 * n) ^ 2 := by
  refine (RealExpr.cost_le (M := 2 * n) (k := 2) (by omega) (by decide) ?_).trans
    (Nat.mul_le_mul_right _ (by decide))
  simp only [answerE, pow2, tabIx, RealExpr.Bounded, NatExpr.Bounded, NatExpr.eval, ne_eq,
    not_false_eq_true, zero_ne_one, Function.update_of_ne, Function.update_self, h0]
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first | trivial | omega

private theorem eval_answerE {s : Store} {ρ : ℕ → ℕ} (hn : 2 ≤ n) (h0 : ρ 0 = n)
    (h : ∀ t < n, Filled S hp G (n + (n - 2)) t s) :
    answerE.eval s ρ = ∑ t ∈ range n, clusterTable S hp G (n + (n - 2)) t (range (n - 1)) := by
  simp only [answerE, RealExpr.eval, NatExpr.eval, tabIx, eval_pow2, bigOp, ite_true, ne_eq,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, not_false_eq_true, zero_ne_one,
    Function.update_of_ne, Function.update_self, h0]
  refine sum_congr rfl fun t ht => ?_
  rw [← h t (mem_range.1 ht) _ Subset.rfl fun c _ => by
    rw [nodeCluster_root S.history hn]; exact subset_univ _]
  rfl

end UnrankedCost

/-- Output-sensitive version of the polynomial-rankings consequence. For a dated tree on $n \ge 2$
leaves, given one ordering as a presentation of the unranked topology, a single program computes
its unranked probability in $O(R n^5)$ operations, including enumeration, where $R$ is the actual
number of rankings. No bound polynomial in $n$ alone is asserted for unrestricted unranked trees. -/
theorem unranked_unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (n : ℕ) (hn : 2 ≤ n) (S : DatedTree n) (G : RankedHistory n), ∃ mem,
      RealExpRAM.run code (C * (rankings n (topology G)).card * n ^ 5) 0 (Cost.input S G) =
        some mem ∧
      mem 0 = geneTreeProb (S.toSpeciesTree (Nat.lt_of_lt_of_le Nat.zero_lt_two hn))
        (· = topology G) := by
  obtain ⟨code, K, hK⟩ := exists_run UnrankedCost.program UnrankedCost.answerE 5
  refine ⟨code, K * 16000, fun n hn S G => ?_⟩
  have h := UnrankedCost.program_spec (S := S) (G := G)
    (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hn (ρ := inputEnv n) rfl
  obtain ⟨mem, hmem, h0⟩ := hK n (Cost.input S G) (by omega) rfl
    (fun w hw => UnrankedCost.input_eq_zero S G hw)
    (K * 16000 * (rankings n (topology G)).card * n ^ 5) (by
      have hN := UnrankedCost.length_closedSets_le_mul (G := G) hn
      generalize (rankings n (topology G)).card = R at hN ⊢
      have hpos := UnrankedCost.length_closedSets_pos (G := G) (n - 1)
      have hR : 0 < R := Nat.pos_of_mul_pos_left (hpos.trans_le hN)
      have h1 := h.1.trans (Nat.mul_le_mul_left (15000 * n ^ 4) hN)
      have h2 := UnrankedCost.cost_answerE_le (n := n) (UnrankedCost.program.eval (inputEnv n)
        (.ofInput (Cost.input S G))) (ρ := inputEnv n) (by omega) rfl
      rw [mul_assoc K, mul_assoc K]
      refine Nat.mul_le_mul_left K ?_
      have h3 : n * 1 ≤ n ^ 5 * R := Nat.mul_le_mul (Nat.le_self_pow (by decide) n) hR
      have h4 : n ^ 2 * 1 ≤ n ^ 5 * R :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide)) hR
      have h5 : 15000 * n ^ 4 * (n * R) = 15000 * (n ^ 5 * R) := by ring
      have h6 : 100 * (2 * n) ^ 2 = 400 * n ^ 2 := by ring
      have h7 : 16000 * R * n ^ 5 = 16000 * (n ^ 5 * R) := by ring
      omega)
  refine ⟨mem, hmem, h0.trans ?_⟩
  rw [geneTreeProb_eq_sum_clusterTable S _ hn, UnrankedCost.eval_answerE hn rfl h.2]

end Domains.Biology.PopulationGenetics.RankedGeneTree
