/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace LocalTestWanted

open Finset
open scoped BigOperators

open Classical in
private lemma project_average {P Q M : Type*} [Fintype P] [Fintype Q] [Fintype M] [Nonempty M]
    (e : Q ↪ P) (v : (Q → M) → ℝ) : (𝔼 h : P → M, v (h ∘ e)) = 𝔼 c, v c := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (fun p => p ∈ Set.range e) (fun _ => M)
  let r : Q ≃ Set.range e := Equiv.ofInjective e e.injective
  let F (g : Set.range e → M) := v (g ∘ r)
  rw [Fintype.expect_equiv E (fun h => v (h ∘ e)) (fun p => F p.1) (fun _ => rfl),
    ← univ_product_univ,expect_product]; simp only [Fintype.expect_const]
  let changeIndex := r.symm.arrowCongr (Equiv.refl M)
  exact Fintype.expect_equiv changeIndex _ _ (fun _ => rfl)

open Classical in
/-- **Independent proof copies preserve the optimum on distinct-address tests.**
A nonadaptive Boolean verifier has finite sets of seeds, proof positions and query indices,
and may read symbols from any alphabet. Within each seed its query addresses must be
distinct. Give each address copies indexed by a nonempty finite set, possibly containing
different answers. Reading independent uniform copies at the probes gives exactly the
mean acceptance obtained by first choosing one uniform copy independently at every address
and using that fixed proof throughout the test. Consequently some ordinary proof accepts
at least as often, and every ordinary proof can be replicated without changing its value.
An empty verifier seed set has mean acceptance zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.31(a), pp. 202–203, asks about preserving the optimum after
duplicating variables in the Boolean reduction of Exercise 7.30. The independent-copy equality
and rounding argument for arbitrary answer types under distinct addresses are proved here. -/
theorem round_independent_proof_copies {P Γ R Q M : Type*} [Fintype P] [Fintype Q]
    [Fintype R] [Fintype M] [Nonempty M] (T : LocalTest P Γ R Q)
    (distinct : ∀ r, Function.Injective (fun i => T.query (r, i))) :
    let value := fun g : P → Γ => 𝔼 r,
      if T.decision r (fun i => g (T.query (r, i))) then (1:ℝ) else 0
    let copied := fun a : P → M → Γ => 𝔼 r, 𝔼 c : Q → M,
      if T.decision r (fun i => a (T.query (r, i)) (c i)) then (1:ℝ) else 0
    (∀ a, copied a = 𝔼 h : P → M, value (fun p => a p (h p))) ∧
      (∀ a, ∃ g, copied a ≤ value g) ∧ ∀ g, copied (fun p _ => g p) = value g := by
  classical
  intro value copied
  have joint a : copied a = 𝔼 h : P → M, value (fun p => a p (h p)) := by
    dsimp only [value,copied]
    conv_rhs => rw [expect_comm]
    apply expect_congr rfl; intro r _
    exact (project_average (M := M) ⟨_,distinct r⟩ (fun c =>
      if T.decision r (fun i => a (T.query (r, i)) (c i)) then (1:ℝ) else 0)).symm
  refine ⟨joint,?_,?_⟩
  · intro a; obtain ⟨h,_,hi⟩ := exists_le_of_le_expect univ_nonempty (joint a).le
    exact ⟨fun p => a p (h p),hi⟩
  · intro g; simp [copied,value]

end LocalTestWanted
