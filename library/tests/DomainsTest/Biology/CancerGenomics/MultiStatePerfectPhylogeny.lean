/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for multi-state perfect phylogeny mixtures, on the frequency tensor of
Supplementary Figure A4 of arXiv:1604.02605 (`n = 2` characters `A = 0`, `B = 1`, `k = 3`
states, `m = 2` samples):

* a complete perfect phylogeny tree `T₁` (`A1`, `B2` children of the root; `A2`, `B1` children
  of `A1`) whose descendant sets, cumulative frequencies and usages are computed exactly, the
  descendant set `D_(A,1) = {1, 2}` making the cumulative frequency `7/10` differ from the raw
  frequency `6/10`;
* `T₁` generates the tensor (multi-state sum condition), is a threaded spanning tree of its
  ancestry graph, and is consistent with chain/star state trees;
* a tree `T₂` that fails the multi-state sum condition at the root and does not generate it;
* state trees with which `T₁` is not consistent; valid and invalid descendant set pairs;
* with no characters the usage matrix is not determined by the generating equations;
* for two states every descendant set is a singleton, cumulative frequencies are state-`1`
  frequencies, and the sum condition shows that a one-character tree generates its tensor. -/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MultiStatePerfectPhylogeny

open Finset Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny
open Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny.CompleteTree

/-- The vertex labels `A1, A2, B1, B2` (character `A = 0`, `B = 1`). -/
def a1 : Label (Fin 2) 3 := ⟨(0, 1), by decide⟩
/-- The label `A2`. -/
def a2 : Label (Fin 2) 3 := ⟨(0, 2), by decide⟩
/-- The label `B1`. -/
def b1 : Label (Fin 2) 3 := ⟨(1, 1), by decide⟩
/-- The label `B2`. -/
def b2 : Label (Fin 2) 3 := ⟨(1, 2), by decide⟩

/-- The frequency tensor of Supplementary Figure A4, `F p c i` for sample `p`, character `c`
and state `i`: `F₀ = [[0.3, 0.2], [0.4, 0.5]]`, `F₁ = [[0.6, 0.5], [0.3, 0.1]]`,
`F₂ = [[0.1, 0.3], [0.3, 0.4]]` (rows samples, columns characters). -/
noncomputable def F : Fin 2 → Fin 2 → Fin 3 → ℝ :=
  ![![![3 / 10, 6 / 10, 1 / 10], ![2 / 10, 5 / 10, 3 / 10]],
    ![![4 / 10, 3 / 10, 3 / 10], ![5 / 10, 1 / 10, 4 / 10]]]

theorem isFrequencyTensor_F : IsFrequencyTensor F := by
  refine ⟨fun p c i => ?_, fun p c => ?_⟩
  · fin_cases p <;> fin_cases c <;> fin_cases i <;> norm_num [F]
  · fin_cases p <;> fin_cases c <;> norm_num [F, Fin.sum_univ_succ]

/-- `T₁`: `A1` and `B2` are children of the root; `A2` and `B1` are children of `A1`. -/
def T₁ : CompleteTree (Fin 2) 3 where
  parent x := if x = a2 ∨ x = b1 then some a1 else none
  reachesRoot x := ⟨2, by revert x; decide⟩

/-- `T₂`: `A1`, `B1` and `B2` are children of the root; `A2` is a child of `A1`. -/
def T₂ : CompleteTree (Fin 2) 3 where
  parent x := if x = a2 then some a1 else none
  reachesRoot x := ⟨2, by revert x; decide⟩

theorem univ_vertex :
    (univ : Finset (Vertex (Fin 2) 3)) = {none, some a1, some a2, some b1, some b2} := by
  decide

/-! ### Descendant sets, children and state vectors of `T₁` -/

theorem T₁_descSet_a1 : T₁.descSet a1 = {1, 2} := by decide
theorem T₁_descSet_a2 : T₁.descSet a2 = {2} := by decide
theorem T₁_descSet_b1 : T₁.descSet b1 = {1} := by decide
theorem T₁_descSet_b2 : T₁.descSet b2 = {2} := by decide

theorem T₁_children_none : T₁.children none = {a1, b2} := by decide
theorem T₁_children_a1 : T₁.children (some a1) = {a2, b1} := by decide
theorem T₁_children_a2 : T₁.children (some a2) = ∅ := by decide
theorem T₁_children_b1 : T₁.children (some b1) = ∅ := by decide
theorem T₁_children_b2 : T₁.children (some b2) = ∅ := by decide

/-- The state vector of `B1` is `(A, B) = (1, 1)`: it inherits state `1` of `A` from `A1`. -/
example : T₁.state (some b1) 0 = 1 ∧ T₁.state (some b1) 1 = 1 := by decide

/-- `A2` has state `(2, 0)`, and the root `(0, 0)`. -/
example : T₁.state (some a2) 0 = 2 ∧ T₁.state (some a2) 1 = 0 ∧ T₁.state none 0 = 0 := by
  decide

/-- `T_(A,1) = {A1, B1}`: the vertices where `A` has state `1`. -/
example : T₁.stateClass 0 1 = {some a1, some b1} := by decide

/-- The subtree of `A1` is `{A1, A2, B1}`, the union of `T_(A,1)` and `T_(A,2)`
(`D_(A,1) = {1, 2}`). -/
example : T₁.subtree (some a1) = {some a1, some a2, some b1} := by decide

/-- Descendant sets of `A` are nested along ancestry: `D_(A,2) ⊆ D_(A,1)` and `A1 ≺ A2`. -/
example : T₁.descSet a2 ⊆ T₁.descSet a1 ∧ T₁.Anc (some a1) (some a2) := by decide

/-! ### Cumulative frequencies and the exact usage matrix of `T₁` -/

/-- **Multi-state cumulative frequency differs from the raw frequency**: in sample `0`,
`f⁺(D_(A,1)) = f_(A,1) + f_(A,2) = 6/10 + 1/10 = 7/10`, while `f_(A,1) = 6/10`. -/
example : T₁.cumFreq F 0 (some a1) = 7 / 10 ∧ F 0 0 1 = 6 / 10 := by
  simp only [cumFreq, T₁_descSet_a1]
  simp [a1, F]
  norm_num

/-- The usage formula on `T₁`: sample `0` has usages `(root, A1, A2, B1, B2) =
(0, 1/10, 1/10, 1/2, 3/10)` and sample `1` has `(0, 1/5, 3/10, 1/10, 2/5)`. -/
theorem T₁_usage :
    (T₁.usage F 0 none = 0 ∧ T₁.usage F 0 (some a1) = 1 / 10 ∧
      T₁.usage F 0 (some a2) = 1 / 10 ∧ T₁.usage F 0 (some b1) = 1 / 2 ∧
      T₁.usage F 0 (some b2) = 3 / 10) ∧
    (T₁.usage F 1 none = 0 ∧ T₁.usage F 1 (some a1) = 1 / 5 ∧
      T₁.usage F 1 (some a2) = 3 / 10 ∧ T₁.usage F 1 (some b1) = 1 / 10 ∧
      T₁.usage F 1 (some b2) = 2 / 5) := by
  simp +decide only [usage, T₁_children_none, T₁_children_a1, T₁_children_a2, T₁_children_b1,
    T₁_children_b2, sum_insert, sum_singleton, sum_empty, mem_singleton, cumFreq, T₁_descSet_a1,
    T₁_descSet_a2, T₁_descSet_b1, T₁_descSet_b2]
  simp [a1, a2, b1, b2, F]
  norm_num

/-- `T₁` satisfies the multi-state sum condition for `F`. -/
theorem T₁_mssc : T₁.MSSC F := by
  intro p v
  have hv : v ∈ (univ : Finset (Vertex (Fin 2) 3)) := mem_univ v
  rw [univ_vertex] at hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> fin_cases p <;>
    simp +decide only [T₁_children_none, T₁_children_a1, T₁_children_a2, T₁_children_b1,
      T₁_children_b2, sum_insert, sum_singleton, sum_empty, mem_singleton, cumFreq,
      T₁_descSet_a1, T₁_descSet_a2, T₁_descSet_b1, T₁_descSet_b2] <;>
    simp [a1, a2, b1, b2, F] <;>
    norm_num

/-- **`T₁` generates `F`** (Theorem 1). -/
theorem T₁_generates : T₁.Generates F :=
  (T₁.generates_iff_mssc isFrequencyTensor_F.2).2 T₁_mssc

/-- The usage matrix of `T₁` is a usage matrix that mixes `T₁` into `F`, and it is the only
matrix that does (Lemma 1). -/
example : T₁.GeneratedBy F (T₁.usage F) := T₁.generatedBy_usage F isFrequencyTensor_F.2

example (U : Fin 2 → Vertex (Fin 2) 3 → ℝ) (hU : T₁.GeneratedBy F U) :
    U 0 (some b1) = 1 / 2 := by
  rw [T₁.eq_usage_of_generatedBy isFrequencyTensor_F.2 hU]
  exact T₁_usage.1.2.2.2.1

/-- `F = U B` for the usage matrix of `T₁` and its binary matrix. -/
example : Matrix.of (fun p (q : Fin 2 × Fin 3) => F p q.1 q.2) =
    Matrix.of (T₁.usage F) * T₁.binaryMatrix :=
  (T₁.generatedBy_iff_mul F _).1 (T₁.generatedBy_usage F isFrequencyTensor_F.2)

/-- **`T₁` is a threaded spanning tree of the ancestry graph `G_F`** (Theorem 2). -/
example : T₁.IsThreadedSpanningTree F :=
  ((T₁.generates_iff_threaded isFrequencyTensor_F).1 T₁_generates).1

/-- Corollary 1 on `T₁`: `A1 ≺ B1`, so `({1, 2}, {1})` is a valid descendant set pair for
`(A, 1)` and `(B, 1)`. -/
example : IsValidPair F a1.1 b1.1 (univ.erase 0) {1} :=
  T₁.isValidPair_erase_zero_singleton T₁_generates (by decide) (by decide)

/-! ### A tree that does not generate `F` -/

theorem T₂_children_none : T₂.children none = {a1, b1, b2} := by decide
theorem T₂_descSet_a1 : T₂.descSet a1 = {1, 2} := by decide
theorem T₂_descSet_b1 : T₂.descSet b1 = {1} := by decide
theorem T₂_descSet_b2 : T₂.descSet b2 = {2} := by decide

/-- At the root of `T₂`, the children's cumulative frequencies in sample `0` add up to
`7/10 + 1/2 + 3/10 = 3/2 > 1`: the multi-state sum condition fails, and the usage formula
gives the root the negative usage `-1/2`. -/
example : T₂.usage F 0 none = -1 / 2 := by
  simp +decide only [usage, T₂_children_none, sum_insert, sum_singleton, mem_insert,
    mem_singleton, cumFreq, T₂_descSet_a1, T₂_descSet_b1, T₂_descSet_b2]
  simp [a1, b1, b2, F]
  norm_num

theorem T₂_not_mssc : ¬ T₂.MSSC F := by
  intro h
  have := h 0 none
  simp +decide only [T₂_children_none, sum_insert, sum_singleton, mem_insert, mem_singleton,
    cumFreq, T₂_descSet_a1, T₂_descSet_b1, T₂_descSet_b2] at this
  simp [a1, b1, b2, F] at this
  norm_num at this

theorem T₂_not_generates : ¬ T₂.Generates F := fun h =>
  T₂_not_mssc ((T₂.generates_iff_mssc isFrequencyTensor_F.2).1 h)

/-! ### Valid descendant set pairs -/

/-- `({1, 2}, {1})` is a valid pair for `(A, 1)` and `(B, 1)`: `f_(B,1) ≤ f_(A,1) + f_(A,2)`
in both samples (`1/2 ≤ 7/10` and `1/10 ≤ 6/10`). -/
example : IsValidPair F (0, 1) (1, 1) {1, 2} {1} := by
  refine ⟨by decide, fun p => ?_, by decide⟩
  fin_cases p <;> simp [cumSet, F] <;> norm_num

/-- `({1}, {1, 2})` is not a valid pair for `(B, 1)` and `(A, 1)`: in sample `0`,
`f_(A,1) + f_(A,2) = 7/10 > 1/2 = f_(B,1)`. -/
example : ¬ IsValidPair F (1, 1) (0, 1) {1} {1, 2} := by
  rintro ⟨-, h, -⟩
  have := h 0
  simp [cumSet, F] at this
  norm_num at this

/-- Within one character the second set must be strictly smaller: `({2}, {2})` is not a valid
pair for `(A, 1)` and `(A, 2)` although the ancestry inequality holds. -/
example : ¬ IsValidPair F (0, 1) (0, 2) {2} {2} := by
  rintro ⟨-, -, h⟩
  exact (h rfl).ne rfl

/-- Lemma 2: enlarging the first set keeps a pair valid. -/
example : IsValidPair F (0, 1) (1, 1) univ {1} :=
  IsValidPair.mono isFrequencyTensor_F.1
    (show IsValidPair F (0, 1) (1, 1) {1, 2} {1} from by
      refine ⟨by decide, fun p => ?_, by decide⟩
      fin_cases p <;> simp [cumSet, F] <;> norm_num)
    (subset_univ _) subset_rfl

/-! ### Cladistic characters -/

/-- State trees: `S_A` is the chain `0 → 1 → 2` and `S_B` the star `0 → 1`, `0 → 2`. -/
def S : StateTrees (Fin 2) 3 where
  parent c j := if c = 0 ∧ j.1 = 2 then 1 else 0
  reachesZero c i := ⟨2, by revert c i; decide⟩

/-- State trees in which both characters are stars. -/
def S' : StateTrees (Fin 2) 3 where
  parent _ _ := 0
  reachesZero c i := ⟨2, by revert c i; decide⟩

theorem T₁_consistentWith_S : T₁.ConsistentWith S := by
  unfold ConsistentWith
  decide

/-- `T₁` is not consistent with star state trees: `A1 ≺_{T₁} A2`, but `1 ⊀ 2` in the star. -/
example : ¬ T₁.ConsistentWith S' := by
  intro h
  have h1 : T₁.Anc (vtx ((0 : Fin 2), (1 : Fin 3))) (vtx (0, 2)) := by decide
  have h2 : ¬ S'.Anc 0 1 2 := by decide
  exact h2 ((h 0 1 2).1 h1)

/-- **Proposition 2** on `T₁`: `T₁` is a threaded spanning tree of the cladistic ancestry graph
`G_(F,S)` satisfying the multi-state sum condition for the descendant sets of `S`. -/
example : T₁.IsCladisticThreaded F S ∧ T₁.MSSCWith F S :=
  (T₁.generates_and_consistentWith_iff isFrequencyTensor_F S).1
    ⟨T₁_generates, T₁_consistentWith_S⟩

/-! ### Degenerate cases -/

/-- The tree with no characters: the root alone. -/
def T₀ : CompleteTree Empty 2 where
  parent x := x.1.1.elim
  reachesRoot x := x.1.1.elim

/-- With no characters every matrix satisfies the generating equations (there are none), so the
usage matrix is not determined by them; the root's usage is `1` only for a usage matrix. -/
example : T₀.GeneratedBy (fun (_ : Unit) (c : Empty) _ => c.elim) (fun _ _ => 5) ∧
    T₀.usage (fun (_ : Unit) (c : Empty) _ => c.elim) () none = 1 := by
  refine ⟨fun _ c => c.elim, ?_⟩
  have : T₀.children none = ∅ := by decide
  simp [usage, this, cumFreq]

/-- One character, two states: `D_(A,1) = {1}`. -/
def Tbin : CompleteTree (Fin 1) 2 where
  parent _ := none
  reachesRoot _ := ⟨1, rfl⟩

example (y : Label (Fin 1) 2) : Tbin.descSet y = {1} := by
  rw [descSet_eq_singleton_of_two]
  congr 1
  exact Fin.eq_of_val_eq (by have := y.2; omega)

/-- With two states the cumulative frequency of `v(A,1)` is the raw frequency of state `1`. -/
example (G : Unit → Fin 1 → Fin 2 → ℝ) :
    Tbin.cumFreq G () (some ⟨(0, 1), by decide⟩) = G () 0 1 :=
  Tbin.cumFreq_some_of_two G () _

/-- One sample, one character: state `0` with frequency `7/10`, state `1` with `3/10`. -/
noncomputable def Fbin : Unit → Fin 1 → Fin 2 → ℝ := fun _ _ s => if s = 0 then 7 / 10 else 3 / 10

/-- The sum condition for `Tbin` and `Fbin`: the root's child has state-`1` frequency
`3/10 ≤ 1` and the leaf has no children, so `Tbin` generates `Fbin`. -/
example : Tbin.Generates Fbin := by
  have hF : ∀ (p : Unit) (c : Fin 1), ∑ s : Fin 2, Fbin p c s = 1 := by
    intro p c
    rw [Fin.sum_univ_two]
    norm_num [Fbin]
  rw [Tbin.generates_iff_mssc hF, Tbin.mssc_iff_of_two]
  have h0 : Tbin.children none = {⟨(0, 1), by decide⟩} := by decide
  intro p
  refine ⟨?_, fun y => ?_⟩
  · rw [h0, sum_singleton]
    norm_num [Fbin]
  · have hy : Tbin.children (some y) = ∅ := by revert y; decide
    rw [hy, sum_empty]
    norm_num [Fbin]

end DomainsTest.Biology.CancerGenomics.MultiStatePerfectPhylogeny
