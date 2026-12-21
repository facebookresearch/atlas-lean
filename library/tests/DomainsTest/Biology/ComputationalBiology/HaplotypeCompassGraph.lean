/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for compass graphs and conflicting cycles

`M0` has fragments `[0, 0, -]`, `[-, 0, 0]` and `[0, -, 1]`: its compass graph is a triangle with
weights `w(0, 1) = w(1, 2) = 1` and `w(0, 2) = -1`, so the triangle is conflicting, and only
fragments `1` and `2` conflict. In `M1` the fragments `[0, 0, -]`, `[1, -, 0]` and `[-, 1, 1]`
conflict pairwise, so `M1` is not feasible. `M2` has one fragment `[0, 1, -]`, `M3` has
fragments `[0, 0]`, `[1, 1]` and `[0, 1]` (weight `1 + 1 - 1 = 1`), and `M4` has fragments
`[0, 0]` and `[0, 1]` (weight `0`).
-/

@[expose] public section

namespace DomainsTest.HaplotypeCompassGraph

open SimpleGraph Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-- Fragments `[0, 0, -]`, `[-, 0, 0]`, `[0, -, 1]`. -/
def M0 : Fin 3 → Fin 3 → Option Bool :=
  ![![some false, some false, none], ![none, some false, some false],
    ![some false, none, some true]]

/-- Fragments `[0, 0, -]`, `[1, -, 0]`, `[-, 1, 1]`. -/
def M1 : Fin 3 → Fin 3 → Option Bool :=
  ![![some false, some false, none], ![some true, none, some false],
    ![none, some true, some true]]

/-- One fragment `[0, 1, -]`. -/
def M2 : Fin 1 → Fin 3 → Option Bool := ![![some false, some true, none]]

/-- Fragments `[0, 0]`, `[1, 1]`, `[0, 1]`. -/
def M3 : Fin 3 → Fin 2 → Option Bool :=
  ![![some false, some false], ![some true, some true], ![some false, some true]]

/-- Fragments `[0, 0]` and `[0, 1]`. -/
def M4 : Fin 2 → Fin 2 → Option Bool := ![![some false, some false], ![some false, some true]]

/-! ### Fragment conflict and the fragment conflict graph -/

example : FragmentConflict M0 1 2 := ⟨2, by decide, by decide, by decide⟩
example : ¬ FragmentConflict M0 0 1 := by unfold FragmentConflict; decide
example : ¬ FragmentConflict M0 0 2 := by unfold FragmentConflict; decide
example : ¬ FragmentConflict M0 1 1 := by unfold FragmentConflict; decide

example : (conflictGraph M0).Adj 2 1 := ⟨2, by decide, by decide, by decide⟩
example : ¬ (conflictGraph M0).Adj 0 2 := by
  change ¬ FragmentConflict M0 0 2
  unfold FragmentConflict
  decide

/-- `M0` is feasible: color fragment `2` apart from the others. -/
example : IsFeasible M0 := by
  refine ⟨Coloring.mk (fun v => if v = 2 then (1 : Fin 2) else 0) fun {u v} h => ?_⟩
  change FragmentConflict M0 u v at h
  revert u v
  unfold FragmentConflict
  decide

/-- `M1` is not feasible: its three fragments conflict pairwise. -/
example : ¬ IsFeasible M1 := by
  rintro ⟨C⟩
  have h01 := C.valid (show (conflictGraph M1).Adj 0 1 from ⟨0, by decide, by decide, by decide⟩)
  have h02 := C.valid (show (conflictGraph M1).Adj 0 2 from ⟨1, by decide, by decide, by decide⟩)
  have h12 := C.valid (show (conflictGraph M1).Adj 1 2 from ⟨2, by decide, by decide, by decide⟩)
  revert h01 h02 h12
  generalize C 0 = a
  generalize C 1 = b
  generalize C 2 = c
  revert a b c
  decide

/-! ### The compass graph -/

example : (compassGraph M0).Adj 0 1 := ⟨by decide, 0, by decide, by decide⟩
example : (compassGraph M0).Adj 2 0 := ⟨by decide, 2, by decide, by decide⟩
example : ¬ (compassGraph M2).Adj 0 2 := by
  change ¬ (_ ∧ ∃ i, M2 i 0 ≠ none ∧ M2 i 2 ≠ none)
  decide
example : ¬ (compassGraph M2).Adj 1 1 := fun h => h.1 rfl

/-! ### Counts, weights and majority-rule phasings -/

example : pairCount M0 0 1 false false = 1 := by decide
example : pairCount M0 0 1 true true = 0 := by decide
example : pairCount M0 0 2 false true = 1 := by decide
example : pairCount M0 2 0 true false = 1 := by decide
example : pairCount M0 2 0 false true = 0 := by decide
example : pairCount M3 0 1 true true = 1 := by decide
example : pairCount M3 1 0 true false = 1 := by decide

example : weight M0 0 1 = 1 := by decide
example : weight M0 0 2 = -1 := by decide
example : weight M3 0 1 = 1 := by decide
example : weight M4 0 1 = 0 := by decide
example : weight M2 0 2 = 0 := by decide

example : edgeWeight M0 s(2, 0) = -1 := by decide
example : edgeWeight M0 s(1, 2) = 1 := by decide

example : majorityPhase M0 0 1 = some true := by decide
example : majorityPhase M0 2 0 = some false := by decide
example : majorityPhase M4 0 1 = none := by decide
example : majorityPhase M3 1 0 = some true := by decide

/-! ### Conflicting walks -/

theorem adj01 : (compassGraph M0).Adj 0 1 := ⟨by decide, 0, by decide, by decide⟩
theorem adj12 : (compassGraph M0).Adj 1 2 := ⟨by decide, 1, by decide, by decide⟩
theorem adj20 : (compassGraph M0).Adj 2 0 := ⟨by decide, 2, by decide, by decide⟩

/-- The triangle `0 → 1 → 2 → 0` in any graph containing its three edges. -/
def triangle {H : SimpleGraph (Fin 3)} (h01 : H.Adj 0 1) (h12 : H.Adj 1 2) (h20 : H.Adj 2 0) :
    H.Walk 0 0 :=
  .cons h01 (.cons h12 (.cons h20 .nil))

theorem triangle_isCycle {H : SimpleGraph (Fin 3)} (h01 : H.Adj 0 1) (h12 : H.Adj 1 2)
    (h20 : H.Adj 2 0) : (triangle h01 h12 h20).IsCycle := by
  refine (Walk.cons_isCycle_iff _ _).2 ⟨?_, ?_⟩
  · simp [Walk.cons_isPath_iff]
  · simp

/-- The triangle of `M0` has weights `1, 1, -1`: no phasing agrees with all three edges. -/
theorem triangle_isConflicting {H : SimpleGraph (Fin 3)} (h01 : H.Adj 0 1) (h12 : H.Adj 1 2)
    (h20 : H.Adj 2 0) : IsConflicting M0 (triangle h01 h12 h20) := by
  rintro ⟨h, hh⟩
  have e1 := hh ⟨(0, 1), h01⟩ (by simp [triangle])
  have e2 := hh ⟨(1, 2), h12⟩ (by simp [triangle])
  have e3 := hh ⟨(2, 0), h20⟩ (by simp [triangle])
  dsimp only at e1 e2 e3
  rw [show majorityPhase M0 0 1 = some true by decide] at e1
  rw [show majorityPhase M0 1 2 = some true by decide] at e2
  rw [show majorityPhase M0 2 0 = some false by decide] at e3
  revert e1 e2 e3
  cases h 0 <;> cases h 1 <;> cases h 2 <;> decide

/-- The path `0 → 1 → 2` of positive edges is not conflicting: all SNPs on one haplotype. -/
example : ¬ IsConflicting M0 (Walk.cons adj01 (Walk.cons adj12 Walk.nil)) := by
  intro hc
  apply hc
  refine ⟨fun _ => false, fun d hd => ?_⟩
  simp only [Walk.darts_cons, Walk.darts_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> decide

/-! ### The matrix of a graph -/

theorem top01 : s(0, 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by simp

example : conflictMatrix (⊤ : SimpleGraph (Fin 3)) 1 ⟨s(0, 1), top01⟩ = some true := by decide
example : conflictMatrix (⊤ : SimpleGraph (Fin 3)) 0 ⟨s(0, 1), top01⟩ = some false := by decide
example : conflictMatrix (⊤ : SimpleGraph (Fin 3)) 2 ⟨s(0, 1), top01⟩ = none := by decide

/-! ### Edge and vertex removal -/

/-- Removing the negative edge `s(0, 2)` of weight `-1` makes `M0` conflict-free at cost `1`. -/
example : IsMWERFeasible M0 1 := by
  refine ⟨{s(0, 2)}, ?_, by rw [Finset.sum_singleton]; decide, fun u c _ hc => hc ?_⟩
  · intro e he
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at he
    subst he
    exact adj20.symm
  · refine ⟨fun _ => false, fun d _ => ?_⟩
    have hd := d.adj
    rw [deleteEdges_adj] at hd
    have key : ∀ k l : Fin 3, k ≠ l → s(k, l) ≠ s(0, 2) → majorityPhase M0 k l = some true := by
      decide
    exact key _ _ hd.1.1 fun h => hd.2 (by simp [h])

/-- At cost `0` nothing can be removed, and the triangle stays conflicting. -/
example : ¬ IsMWERFeasible M0 0 := by
  rintro ⟨R, hR, hcost, hcyc⟩
  have hone : ∀ e ∈ R, (1 : ℤ) ≤ |edgeWeight M0 e| := by
    intro e he
    have hadj := hR (Finset.mem_coe.2 he)
    revert hadj
    refine Sym2.ind (fun k l => ?_) e
    intro hadj
    have key : ∀ k l : Fin 3, k ≠ l → (1 : ℤ) ≤ |weight M0 k l| := by decide
    exact key k l hadj.1
  have hcard := Finset.card_nsmul_le_sum R (fun e => |edgeWeight M0 e|) 1 hone
  have hR0 : R = ∅ := by
    rw [← Finset.card_eq_zero]
    simp only [nsmul_eq_mul, mul_one] at hcard
    omega
  subst hR0
  have g01 : ((compassGraph M0).deleteEdges ↑(∅ : Finset (Sym2 (Fin 3)))).Adj 0 1 :=
    (deleteEdges_adj ..).2 ⟨adj01, by simp⟩
  have g12 : ((compassGraph M0).deleteEdges ↑(∅ : Finset (Sym2 (Fin 3)))).Adj 1 2 :=
    (deleteEdges_adj ..).2 ⟨adj12, by simp⟩
  have g20 : ((compassGraph M0).deleteEdges ↑(∅ : Finset (Sym2 (Fin 3)))).Adj 2 0 :=
    (deleteEdges_adj ..).2 ⟨adj20, by simp⟩
  exact hcyc 0 (triangle g01 g12 g20) (triangle_isCycle g01 g12 g20)
    (triangle_isConflicting g01 g12 g20)

/-- Removing SNP `2` (weight `1`) leaves the positive edge `s(0, 1)`. -/
example : IsMWVRFeasible M0 (fun _ => 1) 1 := by
  refine ⟨{2}, by decide, fun _ => false, fun k l hk hl hkl => ?_⟩
  have key : ∀ k l : Fin 3, k ≠ 2 → l ≠ 2 → k ≠ l → majorityPhase M0 k l = some true := by
    decide
  exact key k l (by simpa using hk) (by simpa using hl) hkl.1

/-- At cost `0` no SNP is removed, and no phasing agrees with the whole triangle. -/
example : ¬ IsMWVRFeasible M0 (fun _ => 1) 0 := by
  rintro ⟨L, hL, h, hh⟩
  have hL0 : L = ∅ := by simpa using hL
  subst hL0
  have e1 := hh (by simp) (by simp) adj01
  have e2 := hh (by simp) (by simp) adj12
  have e3 := hh (by simp) (by simp) adj20
  rw [show majorityPhase M0 0 1 = some true by decide] at e1
  rw [show majorityPhase M0 1 2 = some true by decide] at e2
  rw [show majorityPhase M0 2 0 = some false by decide] at e3
  revert e1 e2 e3
  cases h 0 <;> cases h 1 <;> cases h 2 <;> decide

/-! ### Weighted costs, non-complete compass graphs and zero-weight edges -/

/-- `M0` with every fragment read twice: compass weights `2`, `2` and `-2`. -/
def M0d : Fin 6 → Fin 3 → Option Bool :=
  ![![some false, some false, none], ![none, some false, some false],
    ![some false, none, some true], ![some false, some false, none],
    ![none, some false, some false], ![some false, none, some true]]

/-- Fragments `[0, 0, -]`, `[-, 0, 0]`, `[0, -, 0]`, `[0, -, 1]`: `w(0, 2) = 1 - 1 = 0`. -/
def Mz : Fin 4 → Fin 3 → Option Bool :=
  ![![some false, some false, none], ![none, some false, some false],
    ![some false, none, some false], ![some false, none, some true]]

theorem dadj01 : (compassGraph M0d).Adj 0 1 := ⟨by decide, 0, by decide, by decide⟩
theorem dadj12 : (compassGraph M0d).Adj 1 2 := ⟨by decide, 1, by decide, by decide⟩
theorem dadj20 : (compassGraph M0d).Adj 2 0 := ⟨by decide, 2, by decide, by decide⟩
theorem zadj20 : (compassGraph Mz).Adj 2 0 := ⟨by decide, 2, by decide, by decide⟩

/-- Removing the zero-weight edge `s(0, 2)` of `Mz` costs `0`. -/
example : IsMWERFeasible Mz 0 := by
  refine ⟨{s(0, 2)}, ?_, by rw [Finset.sum_singleton]; decide, fun u c _ hc => hc ?_⟩
  · intro e he
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at he
    subst he
    exact zadj20.symm
  · refine ⟨fun _ => false, fun d _ => ?_⟩
    have hd := d.adj
    rw [deleteEdges_adj] at hd
    have key : ∀ k l : Fin 3, k ≠ l → s(k, l) ≠ s(0, 2) → majorityPhase Mz k l = some true := by
      decide
    exact key _ _ hd.1.1 fun h => hd.2 (by simp [h])

/-- Every edge of `M0d` costs `2`, so a budget of `1` removes nothing. -/
example : ¬ IsMWERFeasible M0d 1 := by
  rintro ⟨R, hR, hcost, hcyc⟩
  have htwo : ∀ e ∈ R, (2 : ℤ) ≤ |edgeWeight M0d e| := by
    intro e he
    have hadj := hR (Finset.mem_coe.2 he)
    revert hadj
    refine Sym2.ind (fun k l => ?_) e
    intro hadj
    have key : ∀ k l : Fin 3, k ≠ l → (2 : ℤ) ≤ |weight M0d k l| := by decide
    exact key k l hadj.1
  have hcard := Finset.card_nsmul_le_sum R (fun e => |edgeWeight M0d e|) 2 htwo
  have hR0 : R = ∅ := by
    rw [← Finset.card_eq_zero]
    simp only [nsmul_eq_mul] at hcard
    omega
  subst hR0
  have g01 : ((compassGraph M0d).deleteEdges ↑(∅ : Finset (Sym2 (Fin 3)))).Adj 0 1 :=
    (deleteEdges_adj ..).2 ⟨dadj01, by simp⟩
  have g12 : ((compassGraph M0d).deleteEdges ↑(∅ : Finset (Sym2 (Fin 3)))).Adj 1 2 :=
    (deleteEdges_adj ..).2 ⟨dadj12, by simp⟩
  have g20 : ((compassGraph M0d).deleteEdges ↑(∅ : Finset (Sym2 (Fin 3)))).Adj 2 0 :=
    (deleteEdges_adj ..).2 ⟨dadj20, by simp⟩
  refine hcyc 0 (triangle g01 g12 g20) (triangle_isCycle g01 g12 g20) ?_
  rintro ⟨h, hh⟩
  have e1 := hh ⟨(0, 1), g01⟩ (by simp [triangle])
  have e2 := hh ⟨(1, 2), g12⟩ (by simp [triangle])
  have e3 := hh ⟨(2, 0), g20⟩ (by simp [triangle])
  dsimp only at e1 e2 e3
  rw [show majorityPhase M0d 0 1 = some true by decide] at e1
  rw [show majorityPhase M0d 1 2 = some true by decide] at e2
  rw [show majorityPhase M0d 2 0 = some false by decide] at e3
  revert e1 e2 e3
  cases h 0 <;> cases h 1 <;> cases h 2 <;> decide

/-- With SNP weights `2`, a budget of `1` removes no SNP. -/
example : ¬ IsMWVRFeasible M0 (fun _ => 2) 1 := by
  rintro ⟨L, hL, h, hh⟩
  have hL0 : L = ∅ := by
    rw [← Finset.card_eq_zero]
    simp only [Finset.sum_const, smul_eq_mul] at hL
    omega
  subst hL0
  have e1 := hh (by simp) (by simp) adj01
  have e2 := hh (by simp) (by simp) adj12
  have e3 := hh (by simp) (by simp) adj20
  rw [show majorityPhase M0 0 1 = some true by decide] at e1
  rw [show majorityPhase M0 1 2 = some true by decide] at e2
  rw [show majorityPhase M0 2 0 = some false by decide] at e3
  revert e1 e2 e3
  cases h 0 <;> cases h 1 <;> cases h 2 <;> decide

/-- With SNP weights `2, 2, 1`, removing SNP `2` fits a budget of `1`. -/
example : IsMWVRFeasible M0 ![2, 2, 1] 1 := by
  refine ⟨{2}, by decide, fun _ => false, fun k l hk hl hkl => ?_⟩
  have key : ∀ k l : Fin 3, k ≠ 2 → l ≠ 2 → k ≠ l → majorityPhase M0 k l = some true := by
    decide
  exact key k l (by simpa using hk) (by simpa using hl) hkl.1

/-- SNPs `0` and `2` of `M2` share no fragment, so only the edge `s(0, 1)` constrains `h`. -/
example : IsMWVRFeasible M2 (fun _ => 1) 0 := by
  refine ⟨∅, by simp, fun k => decide (k = 1), fun k l _ _ hkl => ?_⟩
  have key : ∀ k l : Fin 3, (k ≠ l ∧ ∃ i, M2 i k ≠ none ∧ M2 i l ≠ none) →
      majorityPhase M2 k l = some (decide (k = 1) == decide (l = 1)) := by decide
  exact key k l hkl

/-- The zero-weight compass edge of `M4` has no majority-rule phasing, so it must be removed. -/
example : ¬ IsMWVRFeasible M4 (fun _ => 1) 0 := by
  rintro ⟨L, hL, h, hh⟩
  have hL0 : L = ∅ := by simpa using hL
  subst hL0
  have e := hh (k := 0) (l := 1) (by simp) (by simp) ⟨by decide, 0, by decide, by decide⟩
  rw [show majorityPhase M4 0 1 = none by decide] at e
  cases e

end DomainsTest.HaplotypeCompassGraph
