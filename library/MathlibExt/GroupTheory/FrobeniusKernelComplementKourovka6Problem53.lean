/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FrobeniusGroupShared
import MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53EmbedsInFrobeniusKernelWithRightOrderableComplementHolds

/-!
# Embedding in a Frobenius kernel (Kourovka Notebook Problem 6.53)

Every group embeds in the kernel of a Frobenius group. The theorem
`embedsInFrobeniusKernelWithRightOrderableComplement_holds` gives, for each group `K` and each
nontrivial group `R` with a linear order preserved by right multiplication, a Frobenius group whose
kernel contains a copy of `K` and whose complement is isomorphic to `R`. Here `R` is the infinite
cyclic group with its usual order.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 6.53 (V. P. Shunkov).
* V. V. Bludov, *On Frobenius groups*, Siberian Mathematical Journal 38 (1997), no. 6,
  1054–1056, first result (zbMATH review Zbl 0941.20027): <https://doi.org/10.1007/BF02675933>.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted

open MathlibExt.GroupTheory.FrobeniusGroupShared (IsFrobeniusGroup)

/-- Kourovka 6.53 (V. P. Shunkov), first answer: every group embeds into the kernel of some
Frobenius group. -/
def everyGroupEmbedsInFrobeniusKernel : Prop :=
  ∀ (K : Type) [Group K], ∃ (G : Type) (_ : Group G) (F H : Subgroup G), IsFrobeniusGroup F H ∧
    ∃ ι : K →* G, Function.Injective ι ∧ ι.range ≤ F

/-- **Embedding of every group in a Frobenius kernel (Kourovka 6.53), as a statement.** Every group
embeds into the kernel of some Frobenius group. Here $G$ is a Frobenius group with kernel $F$ and
complement $H$ when $F$ is a normal subgroup, $F \cap H = 1$, $FH = G$, $F \ne 1$, $H \ne 1$,
$H \cap gHg^{-1} = 1$ for every $g \in G \setminus H$, and the nonidentity elements of $F$ are
exactly the elements of $G$ lying in no conjugate of $H$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.53
(V. P. Shunkov), first answer; resolution:
V. V. Bludov, On Frobenius groups, Siberian Math. J. 38 (1997), no. 6, 1054-1056, first result
(zbMATH review Zbl 0941.20027), https://doi.org/10.1007/BF02675933. -/
public theorem everyGroupEmbedsInFrobeniusKernel_holds : everyGroupEmbedsInFrobeniusKernel := by
  intro K _
  obtain ⟨G, _, F, H, h, hι, _⟩ := embedsInFrobeniusKernelWithRightOrderableComplement_holds K
    (Multiplicative ℤ) inferInstance ⟨inferInstance, fun _ _ c h => mul_le_mul_left h c⟩
  exact ⟨G, _, F, H, h, hι⟩

end MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53Wanted
