/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KmerSetLowerBounds
public import Mathlib.Logic.Equiv.Finset
import Mathlib.Data.Fintype.Card

/-!
# Tests for information-theoretic lower bounds for k-mer set representations

Concrete checks over the binary alphabet `Fin 2` (and `Fin 3` for a universe size): the
universe of `k`-mers, forward and backward extensions of `011`, membership and navigational
structures that store a set as the unary code of its `Encodable` index (with deliberate
misbehaviour off the sets and queries the definitions constrain), the values of
`membershipBound` and `navigationalConstant`, linear and non-linear sets for `k = 2, 3`
(non-linearity by enumerating every string short enough to have pairwise distinct
`(k - 1)`-mers), and navigational structures for linear sets of `3`-mers.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.KmerSetLowerBounds

open Finset Real
open Domains.Biology.ComputationalBiology.KmerSetLowerBounds
open Cslib.Bioinformatics.Assembly.DeBruijn

/-! ### Universe and extensions -/

example : ([0, 1] : List (Fin 2)) ∈ kmerUniverse (Fin 2) 2 := by decide
example : ([0] : List (Fin 2)) ∉ kmerUniverse (Fin 2) 2 := by decide
example : ([0, 1, 1] : List (Fin 2)) ∉ kmerUniverse (Fin 2) 2 := by decide
example : (kmerUniverse (Fin 2) 2).card = 4 := by decide
example : (kmerUniverse (Fin 3) 2).card = 9 := by decide

example : extForward ([0, 1, 1] : List (Fin 2)) = {[1, 1, 0], [1, 1, 1]} := by decide
example : extBackward ([0, 1, 1] : List (Fin 2)) = {[0, 0, 1], [1, 0, 1]} := by decide
example : extensions ([0, 1, 1] : List (Fin 2)) =
    {[1, 1, 0], [1, 1, 1], [0, 0, 1], [1, 0, 1]} := by decide
example : extensions ([0, 0] : List (Fin 2)) = {[0, 0], [0, 1], [1, 0]} := by decide

/-! ### Structures storing the `Encodable` index of a set -/

/-- The unary code of a set of binary words: `encode S` copies of `true`. -/
def code (S : Finset (List (Fin 2))) : List Bool := List.replicate (Encodable.encode S) true

/-- Decode a unary code; `∅` for lengths that index no set. -/
def decodeSet (c : List Bool) : Finset (List (Fin 2)) :=
  (Encodable.decode (α := Finset (List (Fin 2))) c.length).getD ∅

theorem decodeSet_code (S : Finset (List (Fin 2))) : decodeSet (code S) = S := by
  simp [decodeSet, code, Encodable.encodek]

/-- Stores `S` when `S ⊆ Σ^k`, and the empty set otherwise. -/
def subsetCode (k : ℕ) (S : Finset (List (Fin 2))) : List Bool :=
  if S ⊆ kmerUniverse (Fin 2) k then code S else code ∅

/-- Answers membership correctly on `1`-mers and `true` on every other word. -/
def memOne (c : List Bool) (x : List (Fin 2)) : Bool :=
  decide (x ∈ decodeSet c) || decide (x.length ≠ 1)

example : IsMembershipStructure 1 (subsetCode 1) memOne := by
  intro S hS x hx
  simp [subsetCode, hS, memOne, decodeSet_code, mem_kmerUniverse.mp hx]

/-- The constant answer `true` is not a membership structure. -/
example : ¬IsMembershipStructure 1 (fun _ : Finset (List (Fin 2)) => [])
    (fun (_ : List Bool) (_ : List (Fin 2)) => true) := by
  intro h
  have := (h ∅ (empty_subset _) [0] (by decide)).mp rfl
  simp at this

/-- The constant answer `false` is not a membership structure. -/
example : ¬IsMembershipStructure 1 (fun _ : Finset (List (Fin 2)) => [])
    (fun (_ : List Bool) (_ : List (Fin 2)) => false) := by
  intro h
  have := (h {[0]} (by decide) [0] (by decide)).mpr (mem_singleton_self _)
  simp at this

/-- Answers `extensions x ∩ S` for `x ∈ S` and `∅` for `x ∉ S`. -/
def navNeighb (c : List Bool) (x : List (Fin 2)) : Finset (List (Fin 2)) :=
  if x ∈ decodeSet c then extensions x ∩ decodeSet c else ∅

example : IsNavigationalStructure 2 (subsetCode 2) navNeighb := by
  intro S hS x hx
  simp [subsetCode, hS, navNeighb, decodeSet_code, hx]

/-- The empty answer is not a navigational structure: `00` is its own extension. -/
example : ¬IsNavigationalStructure 2 (fun _ : Finset (List (Fin 2)) => [])
    (fun (_ : List Bool) (_ : List (Fin 2)) => (∅ : Finset (List (Fin 2)))) := by
  intro h
  have := h {[0, 0]} (by decide) [0, 0] (mem_singleton_self _)
  revert this
  decide

/-- Reporting every extension, in `S` or not, is not a navigational structure: `01` and `10`
extend `00` but lie outside `{00}`. -/
example : ¬IsNavigationalStructure 2 (fun _ : Finset (List (Fin 2)) => [])
    (fun (_ : List Bool) (x : List (Fin 2)) => extensions x) := by
  intro h
  have := h {[0, 0]} (by decide) [0, 0] (mem_singleton_self _)
  revert this
  decide

/-- Answering only the forward extensions is not a navigational structure. -/
example : ¬IsNavigationalStructure 2 (subsetCode 2)
    (fun c x => if x ∈ decodeSet c then extForward x ∩ decodeSet c else ∅) := by
  intro h
  have := h {[0, 1], [0, 0]} (by decide) [0, 1] (by decide)
  simp only [subsetCode, show ({[0, 1], [0, 0]} : Finset (List (Fin 2))) ⊆
    kmerUniverse (Fin 2) 2 by decide, ↓reduceIte, decodeSet_code] at this
  revert this
  decide

/-- Answering only the backward extensions is not a navigational structure. -/
example : ¬IsNavigationalStructure 2 (subsetCode 2)
    (fun c x => if x ∈ decodeSet c then extBackward x ∩ decodeSet c else ∅) := by
  intro h
  have := h {[0, 0], [0, 1]} (by decide) [0, 0] (by decide)
  simp only [subsetCode, show ({[0, 0], [0, 1]} : Finset (List (Fin 2))) ⊆
    kmerUniverse (Fin 2) 2 by decide, ↓reduceIte, decodeSet_code] at this
  revert this
  decide

/-! ### The bounds `L(n, k)` and `c` -/

example : membershipBound 2 2 3 = logb 2 28 := by norm_num [membershipBound, Nat.choose]
example : membershipBound 3 1 2 = logb 2 9 := by norm_num [membershipBound]
example : membershipBound 4 1 1 = 2 := by
  rw [membershipBound]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

example : navigationalConstant = logb 2 (256 / 27) := by
  rw [navigationalConstant, Real.logb_div (by norm_num) (by norm_num),
    show (256 : ℝ) = 2 ^ 8 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

example : (3.24 : ℝ) < navigationalConstant ∧ navigationalConstant < 3.25 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_lt_log (by norm_num) (show ((3 : ℝ) ^ 75) < 2 ^ 119 by norm_num)
  have h3 := Real.log_lt_log (by norm_num) (show ((2 : ℝ) ^ 19) < 3 ^ 12 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1 h3
  push_cast at h1 h3
  rw [navigationalConstant, Real.logb]
  constructor
  · have : Real.log 3 / Real.log 2 < 119 / 75 := by
      rw [div_lt_iff₀ h2]
      linarith
    linarith
  · have : 19 / 12 < Real.log 3 / Real.log 2 := by
      rw [lt_div_iff₀ h2]
      linarith
    linarith

example : membershipBound 2 2 3 ≤ 2 * logb 2 (2 ^ 3 / 2) + 2 * logb 2 (exp 1) := by
  have := (membershipBound_bounds (σ := 2) (n := 2) (k := 3) (by norm_num)).2
  push_cast at this
  exact this

/-! ### Linear sets -/

/-- Every `j`-mer of a string has length `j`. -/
theorem length_of_mem_kmers {j : ℕ} {x w : List (Fin 2)} (hw : w ∈ kmers j x) :
    w.length = j := by
  simp only [kmers, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  simp only [List.length_take, List.length_drop]
  omega

/-- A binary string with pairwise distinct `j`-mers has at most `2 ^ j + j - 1` letters. -/
theorem length_le_of_nodup {j : ℕ} {x : List (Fin 2)} (h : (kmers j x).Nodup) :
    x.length < 2 ^ j + j := by
  have hsub : (kmers j x).toFinset ⊆ kmerUniverse (Fin 2) j := fun w hw =>
    mem_kmerUniverse.mpr (length_of_mem_kmers (List.mem_toFinset.mp hw))
  have hc := card_le_card hsub
  rw [List.toFinset_card_of_nodup h, card_kmerUniverse, Fintype.card_fin] at hc
  simp only [kmers, List.length_map, List.length_range] at hc
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

/-- Non-linearity by enumeration: if no string short enough to have pairwise distinct
`(k - 1)`-mers has `k`-mer set `S`, then `S` is not linear. -/
theorem not_isLinear_of_forall {k : ℕ} {S : Finset (List (Fin 2))}
    (h : ∀ x ∈ (range (2 ^ (k - 1) + (k - 1))).biUnion (kmerUniverse (Fin 2)),
      (kmers (k - 1) x).Nodup → S ≠ (kmers k x).toFinset) : ¬IsLinear k S := by
  rintro ⟨x, hnd, rfl⟩
  exact h x (mem_biUnion.mpr ⟨x.length, mem_range.mpr (length_le_of_nodup hnd),
    mem_kmerUniverse.mpr rfl⟩) hnd rfl

example : IsLinear 2 ({[0, 1]} : Finset (List (Fin 2))) := ⟨[0, 1], by decide, by decide⟩
example : IsLinear 3 ({[0, 0, 1], [0, 1, 1]} : Finset (List (Fin 2))) :=
  ⟨[0, 0, 1, 1], by decide, by decide⟩
example : IsLinear 3 (∅ : Finset (List (Fin 2))) := ⟨[], by decide, by decide⟩

/-- `{00}` is not linear: its graph has a self-loop. -/
example : ¬IsLinear 2 ({[0, 0]} : Finset (List (Fin 2))) :=
  not_isLinear_of_forall (by decide +kernel)

/-- `{00, 01, 10}`, the `2`-mers of `0010`, is not linear: that string repeats `0`. -/
example : ¬IsLinear 2 ({[0, 0], [0, 1], [1, 0]} : Finset (List (Fin 2))) :=
  not_isLinear_of_forall (by decide +kernel)

/-- `{001, 110}` is not linear, although it lies inside the linear set of `00110`. -/
example : ¬IsLinear 3 ({[0, 0, 1], [1, 1, 0]} : Finset (List (Fin 2))) :=
  not_isLinear_of_forall (by decide +kernel)

/-- A binary linear set of `3`-mers has at most `3` elements. -/
theorem card_le_of_isLinear_three {S : Finset (List (Fin 2))} (h : IsLinear 3 S) :
    S.card ≤ 3 := by
  obtain ⟨x, hnd, rfl⟩ := h
  have hx : x ∈ (range 6).biUnion (kmerUniverse (Fin 2)) :=
    mem_biUnion.mpr ⟨x.length, mem_range.mpr (length_le_of_nodup hnd),
      mem_kmerUniverse.mpr rfl⟩
  have key : ∀ x ∈ (range 6).biUnion (kmerUniverse (Fin 2)),
      (kmers 2 x).Nodup → (kmers 3 x).toFinset.card ≤ 3 := by decide +kernel
  exact key x hx hnd

/-- Stores `S` when `S ⊆ Σ^3` has at most `3` elements, and the empty set otherwise. -/
def smallCode (S : Finset (List (Fin 2))) : List Bool :=
  if S ⊆ kmerUniverse (Fin 2) 3 ∧ S.card ≤ 3 then code S else code ∅

example : IsLinearNavigationalStructure 3 smallCode navNeighb := by
  intro S hlin x hx
  have hsub : S ⊆ kmerUniverse (Fin 2) 3 := by
    obtain ⟨y, -, rfl⟩ := hlin
    exact fun w hw => mem_kmerUniverse.mpr (length_of_mem_kmers (List.mem_toFinset.mp hw))
  simp [smallCode, hsub, card_le_of_isLinear_three hlin, navNeighb, decodeSet_code, hx]

/-- The empty answer is not a navigational structure for linear sets of `3`-mers: in the linear
set `{001, 011}` of `0011`, `011` extends `001`. -/
example : ¬IsLinearNavigationalStructure 3 (fun _ : Finset (List (Fin 2)) => [])
    (fun (_ : List Bool) (_ : List (Fin 2)) => (∅ : Finset (List (Fin 2)))) := by
  intro h
  have := h {[0, 0, 1], [0, 1, 1]} ⟨[0, 0, 1, 1], by decide, by decide⟩ [0, 0, 1] (by decide)
  revert this
  decide

/-- Reporting every extension is not a navigational structure for linear sets of `3`-mers: it
reports the extension `010` of `001`, which is not in the linear set `{001, 011}`. -/
example : ¬IsLinearNavigationalStructure 3 (fun _ : Finset (List (Fin 2)) => [])
    (fun (_ : List Bool) (x : List (Fin 2)) => extensions x) := by
  intro h
  have := h {[0, 0, 1], [0, 1, 1]} ⟨[0, 0, 1, 1], by decide, by decide⟩ [0, 0, 1] (by decide)
  revert this
  decide

/-- A structure for linear sets need not be correct on the full, non-linear, set `Σ^3`. -/
example : ¬IsNavigationalStructure 3 smallCode navNeighb := by
  intro h
  have := h (kmerUniverse (Fin 2) 3) Subset.rfl [0, 0, 0] (by decide)
  simp only [smallCode, show ¬(kmerUniverse (Fin 2) 3 ⊆ kmerUniverse (Fin 2) 3 ∧
    (kmerUniverse (Fin 2) 3).card ≤ 3) by decide, ↓reduceIte, navNeighb, decodeSet_code] at this
  revert this
  decide

end DomainsTest.Biology.ComputationalBiology.KmerSetLowerBounds
