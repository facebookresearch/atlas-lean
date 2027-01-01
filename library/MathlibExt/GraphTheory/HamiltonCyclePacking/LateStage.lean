/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.RotationTest
public import MathlibExt.GraphTheory.HamiltonCyclePacking.MidChain

import Mathlib.Tactic

/-!
# Deterministic stages for a suffix of a packing
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n a : ℕ}

private theorem badCount_anti {V : Type*} {B B' : V → V → Prop} (hb : ∀ x y, B x y → B' x y)
    (P : List V) : badCount B' P ≤ badCount B P := by
  classical
  induction P with
  | nil => exact le_rfl
  | cons x P ih =>
    cases P with
    | nil => exact le_rfl
    | cons y P =>
      simp only [badCount]
      apply Nat.add_le_add _ ih
      split_ifs with h₁ h₂ h₂ <;> first | omega | exact absurd (hb x y h₂) h₁

private theorem ClosedBy.mono {V : Type*} [DecidableEq V] {B B' : V → V → Prop} {σ : Equiv.Perm V}
    {A : Set V} {U Ds : Finset V} {Z Z' : Finset (Sym2 V)} (h : ClosedBy σ B A U Ds Z)
    (hb : ∀ x y, B x y → B' x y) (hz : Z ⊆ Z') : ClosedBy σ B' A U Ds Z' := by
  obtain ⟨C, hC, hc, hcl⟩ := h
  have hf : ∀ x y, FreePair σ B A x y → FreePair σ B' A x y := fun x y h =>
    h.imp id fun h' => h'.imp id fun h'' => ⟨h''.1, h''.2.1, h''.2.2.imp (hb x y) (hb y x)⟩
  have hC' := CyclePath.mono_close (Qc' := fun x y => s(x, y) ∈ Z') (fun _ _ h => hz h) hC
  refine ⟨C, ?_, hc, fun _ _ h₁ h₂ => hz (hcl _ _ h₁ h₂)⟩
  exact ⟨hC'.nodup, hC'.ne, hC'.chain.imp fun x y h => h.imp (hf x y) id,
    hC'.head, hC'.last, hC'.inv, hC'.keep, (Nat.add_le_add_right (badCount_anti hf C) _).trans
      hC'.count⟩

open Classical in
/-- Under the family, disjointness, designation and pivot hypotheses, a pool meeting the rotation
tests supplies pairwise edge-disjoint full cycles using only permitted pairs. -/
theorem HitsTests.family {G Ea E : Finset (Sym2 (Fin n))} {t b z : ℝ}
    (h : HitsTests G Ea E t b z) (hn : 3 ≤ n) (hE : E ⊆ G) (hsep : Disjoint Ea E)
    {σ : ℕ → Equiv.Perm (Fin n)} {X : Finset (Fin n)} {Ds : ℕ → Finset (Fin n)}
    {lam g κ : ℝ} {m s : ℕ} (hg : 0 ≤ g) (hG : ∀ i < a, ∀ x, s(x, σ i x) ∈ G)
    (hσ : ∀ i < a, ∀ x, σ i x ≠ x) (hσ2 : ∀ i < a, ∀ x, σ i (σ i x) ≠ x)
    (hσd : ∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j)
    (hEa : ∀ i < a, ∀ x, s(x, σ i x) ∉ Ea) (hEc : ∀ i < a, ∀ x, s(x, σ i x) ∉ E)
    (hDs : ∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x)
    (hDA : ∀ i < a, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X)
    (hZ : ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) < z)
    (hpiv : ∀ i < a, ∀ τ L, FamState Ea σ Ds lam g i E τ L →
      ∃ S, GoodPivots Ea X (usedPairs τ i) (σ i) L lam g m s κ S ∧
        ∃ Q ⊆ Ea \ usedPairs τ i, (#Q : ℝ) ≤ t ∧ Rotator X S Q b) :
    ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < a, IsFullCycle (τ i)) ∧
      (∀ i < a, ∀ x, (∃ y, s(y, σ i y) = s(x, τ i x)) ∨ s(x, τ i x) ∈ Ea ∨ s(x, τ i x) ∈ E) ∧
      ∀ i < a, ∀ j < a, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y := by
  have aux : ∀ i ≤ a, ∃ τ L Z, Z ⊆ E ∧ #Z ≤ ∑ j ∈ range i, #(Ds j) ∧
      FamState Ea σ Ds lam g i Z τ L := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun _ => 1, fun _ => 0, ∅, empty_subset _, by simp, by simp, by simp,
        by simp, fun v => ?_, ?_⟩
      · simp [usedPairs]
      · simp
    | succ i ih =>
      obtain ⟨τ, L, Z, hz, hzc, hst⟩ := ih (by omega)
      have hir : i < a := hi
      obtain ⟨S, hs, Q, hq, hqt, hrot⟩ := hpiv i hir τ L (hst.mono hz)
      have hT : E ∩ usedPairs τ i ⊆ Z := by
        intro e he
        obtain ⟨he, ht⟩ := mem_inter.mp he
        obtain ⟨j, hj, x, rfl⟩ := mem_usedPairs.mp ht
        rcases hst.mem j hj x with ⟨y, hy⟩ | h' | h'
        · exact absurd (hy.symm ▸ he) (hEc j (by omega) y)
        · exact absurd he (disjoint_left.mp hsep h')
        · exact h'
      have ht : (#(E ∩ usedPairs τ i) : ℝ) < z := by
        refine lt_of_le_of_lt (Nat.cast_le.mpr ((card_le_card hT).trans (hzc.trans ?_))) hZ
        exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      obtain ⟨Y, hy, hyc, hcl⟩ := h.close (by omega) hE ht (hG i hir) (hσ i hir) hs.act
        (hDs i hir) (hDA i hir) (hq.trans sdiff_subset) hqt hrot
      have hze : Z ∪ Y ⊆ E := union_subset hz (hy.trans sdiff_subset)
      obtain ⟨τ', L', hst'⟩ := FamState.step hn hir hg hσ hσ2 hσd hEa
        (fun j hj x he => hEc j hj x (hze he)) (hst.mono subset_union_left) hs
        (hcl.mono (fun _ _ he => mem_sdiff.mp (hq he)) fun e he =>
          mem_sdiff.mpr ⟨mem_union_right _ he, (mem_sdiff.mp (hy he)).2⟩)
      refine ⟨τ', L', _, hze, ?_, hst'⟩
      rw [sum_range_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add hzc hyc)
  obtain ⟨τ, L, Z, hz, -, hst⟩ := aux a le_rfl
  exact ⟨τ, hst.full, (hst.mono hz).mem, hst.disj⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
