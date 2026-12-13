/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian
public import CSLibExt.Complexity.NPComplete.KMedianDefs
import Mathlib.Data.List.GetD

/-!
# The exact threshold for the matrix k-median instance

Use the weighted site-to-site distances as the rows of the existing generalized k-median
model. Its competing assignments need not be sorted or contiguous. For nondecreasing site
coordinates the interval optimizer gives exactly its feasible budgets, including the
empty-instance conventions.
-/

public section

namespace Cslib.Algorithms.Lean.LineKMedian

open Finset MetaMathlibExt.Complexity.NPComplete.KMedian

variable {n : ℕ} (p : Fin n → ℤ) (w : Fin n → ℕ)

/-- **Line-distance instance in the existing k-median model.** Put the weighted cost
of sending client $i$ to site $j$ in matrix entry $(i,j)$, with the supplied facility and
distance budgets. Rows and columns refer to the original site indices.

Source: Grønlund et al., [§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the line
objective. The weighted matrix representation is supplied here. -/
@[expose] def matrixInstance (k budget : ℕ) : KMedianInstance :=
  (List.ofFn (fun i => List.ofFn (price p w i)),k,budget)

private lemma access {α : Type*} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by rw [List.getD_eq_getElem _ _ (by simp)]; simp

private lemma width (k budget) : ((matrixInstance p w k budget).1.getD 0 []).length = n := by
  cases n with
  | zero => simp [matrixInstance]
  | succ n =>
    have h := access (fun i => List.ofFn (price p w i)) (0 : Fin (n+1)) []
    change ((List.ofFn _).getD (0 : Fin (n+1)).val []).length = _; rw [h,List.length_ofFn]

/-- **The line-cost matrix is well formed.** Every client row has one entry for
each original site, including the vacuous case with no clients and no sites.

Source: the discrete line model in Grønlund et al., [§4.2](https://arxiv.org/pdf/1701.07204v4#page=10),
encoded here as a rectangular cost matrix. -/
theorem matrixInstance_wellFormed (k budget) : WellFormed (matrixInstance p w k budget) := by
  intro r hr s hs
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs; simp

private lemma matrix_sum (k budget) (L : List ℕ) (a : Fin n → Fin n)
    (agree : ∀ i, L.getD i.val 0 = (a i).val) :
    (∑ c ∈ range n, ((matrixInstance p w k budget).1.getD c []).getD (L.getD c 0) 0) =
      assignmentCost p w a := by
  rw [← Fin.sum_univ_eq_sum_range]; apply sum_congr rfl; intro i _
  change ((List.ofFn (fun j => List.ofFn (price p w j))).getD i.val []).getD (L.getD i.val 0) 0 = _
  rw [agree,access,access]

/-- **Exact feasibility threshold on sorted line instances.** There exist original
facilities and an assignment meeting the matrix budgets if and only if the solver returns
a plan costing at most the budget. No interval restriction is imposed on the decision
predicate or its witnesses.

Source: Grønlund et al., [§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the
line optimum. Equivalence with the original weighted decision predicate is proved here. -/
theorem feasible_iff (sorted : Monotone p) (k budget : ℕ) :
    KMedianFeasible (matrixInstance p w k budget) ↔ ∃ z, solve p w k = some z ∧ z.1 ≤ budget := by
  have shape : (matrixInstance p w k budget).1.length = n := List.length_ofFn
  obtain ⟨sound,best⟩ := solve_spec p w sorted k; constructor
  · rintro ⟨F,_,count,valid,L,len,inside,under⟩
    rw [width] at valid; rw [shape] at len inside under
    let S := univ.filter fun i : Fin n => i.val ∈ F
    let a (i : Fin n) : Fin n := ⟨L.getD i.val 0,valid _ (inside _ i.isLt)⟩
    have size : S.card ≤ k := by
      have sub : S.image Fin.val ⊆ F.toFinset := by
        intro j m; obtain ⟨i,mi,rfl⟩ := mem_image.mp m
        exact List.mem_toFinset.mpr (mem_filter.mp mi).2
      have h := card_le_card sub; rw [card_image_of_injective _ Fin.val_injective] at h
      exact h.trans ((List.toFinset_card_le F).trans count)
    have mem (i) : a i ∈ S := mem_filter.mpr ⟨mem_univ _,inside i i.isLt⟩
    obtain ⟨z,found,lower⟩ := best S a size mem
    exact ⟨z,found,lower.trans ((matrix_sum p w k budget L a (fun _ => rfl)) ▸ under)⟩
  · rintro ⟨z,found,under⟩; obtain ⟨_,_,size,mem,cost⟩ := sound z found
    let S := facilities z.2; let F := (S.sort (· ≤ ·)).map Fin.val
    let a := assigned z.2; let L := List.ofFn fun i => (a i).val
    have valid {j} : j ∈ F ↔ ∃ i ∈ S, Fin.val i = j := by simp [F]
    have nd : F.Nodup := (S.sort_nodup _).map Fin.val_injective
    refine ⟨F,nd,by simpa [F,S,matrixInstance] using size,fun j m => ?_,L,?_,?_,?_⟩
    · obtain ⟨i,_,rfl⟩ := valid.mp m; rw [width]; exact i.isLt
    · simp [L,shape]
    · intro i hi; rw [shape] at hi; let j : Fin n := ⟨i,hi⟩
      exact valid.mpr ⟨a j,mem j,(access (fun v => (a v).val) j 0).symm⟩
    · rw [shape,matrix_sum p w k budget L a (fun i => access _ i _),cost]; exact under

end Cslib.Algorithms.Lean.LineKMedian
