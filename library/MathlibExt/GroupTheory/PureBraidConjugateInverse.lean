/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ArtinGroup
import MathlibExt.GroupTheory.BraidGroup.Center

/-!
# Pure braids inverted by conjugation

For pure braids `β` and `γ` on `n + 1` strands, `γ * β * γ⁻¹ = β⁻¹` implies `β = 1`.
Indeed, `(γ * β) ^ 2 = γ ^ 2`, so uniqueness of roots in the pure braid group gives `γ * β = γ`.

## Main definitions

* `pureBraidGroup n`: the pure braid group on `n + 1` strands, a subgroup of the Artin group of the
  Coxeter matrix of type `Aₙ`.
* `pureBraidConjInvTrivial`: the statement above, for every number of strands.

## Main results

* `pureBraidConjInvTrivial_holds`: the statement holds.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 11.54 (G. S. Makanin)
  (not read; unverified). UnsolvedMath record UM-00700746 (`KOU-11.54`), dataset
  ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PureBraidConjugateInverseKourovka11Problem54Wanted

/-- **Pure braid group.** For $n \in \mathbb{N}$, the pure (coloured) braid group $P_{n+1}$ on
$n + 1$ strands is the normal closure, in the braid group $B_{n+1}$, of the squares $\sigma_i^2$ of
the standard generators $\sigma_1, \dots, \sigma_n$ of $B_{n+1}$, where $B_{n+1}$ is the Artin
group of the Coxeter matrix of type $A_n$.

This is the kernel of the map $B_{n+1} \to S_{n+1}$, since adding the relations $\sigma_i^2 = 1$ to
the braid relations presents the Coxeter group of type $A_n$, the symmetric group $S_{n+1}$. -/
def pureBraidGroup (n : ℕ) : Subgroup (CoxeterMatrix.A n).ArtinGroup :=
  Subgroup.normalClosure (Set.range fun i => CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A n) i ^ 2)

/-- **Kourovka 11.54: pure braids inverted by conjugation.**
The proposition that for every $n \in \mathbb{N}$ and all pure braids $\beta$ and $\gamma$ on
$n + 1$ strands, the relation $\gamma \beta \gamma^{-1} = \beta^{-1}$ implies $\beta = 1$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 11.54 (G. S. Makanin)
(not read; unverified). -/
def pureBraidConjInvTrivial : Prop :=
  ∀ n : ℕ, ∀ β ∈ pureBraidGroup n, (∃ γ ∈ pureBraidGroup n, γ * β * γ⁻¹ = β⁻¹) → β = 1

end MathlibExt.GroupTheory.PureBraidConjugateInverseKourovka11Problem54Wanted

end

namespace MathlibExt.GroupTheory.PureBraidConjugateInverseKourovka11Problem54Wanted

/--
**Kourovka 11.54: conjugation by a pure braid inverts no nontrivial pure braid.**
Let $n \in \mathbb{N}$ and let $\beta$ and $\gamma$ be pure braids on $n + 1$ strands. If
$\gamma \beta \gamma^{-1} = \beta^{-1}$, then $\beta = 1$.

Sources:
- E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
  21st issue (2026), Archive of Solved Problems, Problem 11.54 (G. S. Makanin)
  (not read; unverified).
- Solution: V. A. Roman'kov, letter of 3 October 1990.
- See also V. G. Bardakov, Russ. Acad. Sci. Sb. Math. 76, no. 1 (1993), 123-153.
-/
public theorem pureBraidConjInvTrivial_holds : pureBraidConjInvTrivial := by
  rintro n β hβ ⟨γ, hγ, h⟩
  refine mul_eq_left.mp (BraidGroup.Pu_zroot two_ne_zero (mul_mem hγ hβ) hγ ?_)
  have h' : β * γ * β = γ := by
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp h, mul_inv_cancel_left]
  rw [zpow_two, zpow_two, mul_assoc, ← mul_assoc β, h']

end MathlibExt.GroupTheory.PureBraidConjugateInverseKourovka11Problem54Wanted
