/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating

open scoped Pointwise

namespace WantedExt.GroupTheory.AlternatingSwapSplittingWanted

/-- **Splitting the symmetric group at a transposition.**
The roadmap attributes the following statement to K. Conrad. Let $n \ge 2$ and let $\tau$ be a
transposition in the symmetric group $S_n$. The alternating group $A_n$ is normal in $S_n$,
and the subgroup $T = \{1, \tau\}$ satisfies $A_n T = S_n$ and $A_n \cap T = \{1\}$. For the
conjugation action $\varphi(t)(\sigma) = t\sigma t^{-1}$ of $T$ on $A_n$, the map
$(\sigma,t) \mapsto \sigma t$ is a group isomorphism from $A_n \rtimes_\varphi T$ to $S_n$.

Source: K. Conrad, *Semidirect products* (Theorem 4.1 and Example 4.2, p. 7;
Example 11.3, p. 23) (not read; unverified). -/
public theorem_wanted alternatingGroup_semidirectProduct_of_isSwap
    (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    2 ≤ n → τ.IsSwap →
    let A := alternatingGroup (Fin n)
    A.Normal ∧ ∃ T : Subgroup (Equiv.Perm (Fin n)),
      (T : Set _) = {1, τ} ∧ (↑A * ↑T : Set (Equiv.Perm (Fin n))) = Set.univ ∧ A ⊓ T = ⊥ ∧
      ∃ φ : T →* MulAut A, (∀ (t : T) (σ : A), (φ t σ).val = MulAut.conj t.val σ.val) ∧
        ∃ e : A ⋊[φ] T ≃* Equiv.Perm (Fin n), ∀ (σ : A) (t : T), e ⟨σ, t⟩ = σ.val * t.val

end WantedExt.GroupTheory.AlternatingSwapSplittingWanted
