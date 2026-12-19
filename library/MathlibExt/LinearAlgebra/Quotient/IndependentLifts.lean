/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independent lifts through a quotient from spanning sets

Let `N` be a subspace of a finite-dimensional vector space `V`. Given `n ≤ dim (V ⧸ N)` subsets
`w 0, …, w (n - 1)` of `V`, each spanning `V`, one can pick `v i ∈ w i` whose images in `V ⧸ N` are
linearly independent.

## Main declarations

* `Submodule.exists_linearIndependent_mkQ_of_span_eq_top`
-/

@[expose] public section


namespace Submodule

/-- If `n ≤ dim (V ⧸ N)` and each of the sets `w i` (`i : Fin n`) spans `V`, then there are
`v i ∈ w i` whose images in `V ⧸ N` are linearly independent. -/
theorem exists_linearIndependent_mkQ_of_span_eq_top
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (N : Submodule K V) (n : ℕ)
    (hn : n ≤ Module.finrank K (V ⧸ N))
    (w : Fin n → Set V)
    (hw : ∀ i, Submodule.span K (w i) = ⊤) :
    ∃ v : Fin n → V, (∀ i, v i ∈ w i) ∧
      LinearIndependent K (fun i => N.mkQ (v i)) := by
  obtain ⟨q, hq⟩ := N.exists_isCompl
  have hqfin : n ≤ Module.finrank K q := by
    rw [← N.quotientEquivOfIsCompl q hq |>.finrank_eq]
    exact hn
  have aux : ∀ n : ℕ, n ≤ Module.finrank K q →
      ∀ w : Fin n → Set V, (∀ i, Submodule.span K (w i) = ⊤) →
      ∃ v : Fin n → V, (∀ i, v i ∈ w i) ∧
        LinearIndependent K (fun i => N.mkQ (v i)) := by
    intro n
    induction n with
    | zero =>
        intro _ w hw
        exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
    | succ n ih =>
        intro hqfin w hw
        have hnq : n ≤ Module.finrank K q := Nat.le_trans (Nat.le_succ n) hqfin
        obtain ⟨u, hu_mem, hu_ind⟩ :=
          ih hnq (fun i => w i.castSucc) (fun i => hw i.castSucc)
        let L : Submodule K V := N ⊔ Submodule.span K (Set.range u)
        have hLlt : Module.finrank K V > Module.finrank K L := by
          have hdisj : Disjoint N (Submodule.span K (Set.range u)) := by
            rw [disjoint_comm, disjoint_def]
            intro y hyspan hyN
            obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hyspan
            have hc : c = 0 := by
              apply (linearIndependent_iff.mp hu_ind)
              rw [Finsupp.linearCombination_apply]
              have hmap : c.sum (fun i a => a • N.mkQ (u i)) =
                  N.mkQ (c.sum fun i a => a • u i) := by
                symm
                rw [map_finsuppSum]
                simp only [map_smul]
              rw [hmap]
              exact Submodule.Quotient.mk_eq_zero (p := N) |>.mpr hyN
            rw [hc]
            simp
          have hspan : Module.finrank K (Submodule.span K (Set.range u)) = n := by
            simpa using finrank_span_eq_card (LinearIndependent.of_comp N.mkQ hu_ind)
          have hLfin : Module.finrank K L = Module.finrank K N + n := by
            change Module.finrank K ↥(N ⊔ Submodule.span K (Set.range u)) =
              Module.finrank K N + n
            have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K := K) N
              (Submodule.span K (Set.range u))
            have hdim' := hdim
            rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim'
            exact hdim'.trans (congrArg (Module.finrank K N + ·) hspan)
          have hVfin : Module.finrank K V = Module.finrank K N + Module.finrank K q := by
            have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K := K) N q
            have hdim' := hdim
            rw [hq.disjoint.eq_bot, hq.codisjoint.eq_top, finrank_bot, finrank_top,
              add_zero] at hdim'
            exact hdim'
          rw [hLfin, hVfin]
          exact Nat.add_lt_add_left (Nat.lt_of_succ_le hqfin) _
        obtain ⟨x, hxw, hxL⟩ : ∃ x ∈ w (Fin.last n), x ∉ L := by
          by_contra! h
          have hspan_le : Submodule.span K (w (Fin.last n)) ≤ L := Submodule.span_le.mpr h
          rw [hw (Fin.last n)] at hspan_le
          exact (lt_top_iff_ne_top.mp (Submodule.lt_top_of_finrank_lt_finrank hLlt))
            (top_unique hspan_le)
        refine ⟨Fin.lastCases x u, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hxw
          · simpa using hu_mem j
        · apply linearIndependent_finSucc'.mpr
          refine ⟨?_, ?_⟩
          · rw [show Fin.init (fun i => N.mkQ (Fin.lastCases x u i)) =
                (fun i => N.mkQ (u i)) by
                  funext i
                  exact congrArg N.mkQ (Fin.lastCases_castSucc i)]
            exact hu_ind
          intro hmem
          apply hxL
          have hspan_mem : x ∈ N ⊔ Submodule.span K (Set.range u) := by
            rw [← Submodule.comap_map_mkQ]
            apply Submodule.mem_comap.mpr
            rw [Submodule.map_span, ← Set.range_comp]
            have hinit : Fin.init (fun i => N.mkQ (Fin.lastCases x u i)) =
                (fun i => N.mkQ (u i)) := by
              funext i
              exact congrArg N.mkQ (Fin.lastCases_castSucc i)
            simpa only [Fin.lastCases_last, hinit, Function.comp_def] using hmem
          exact hspan_mem
  exact aux n hqfin w hw

end Submodule
