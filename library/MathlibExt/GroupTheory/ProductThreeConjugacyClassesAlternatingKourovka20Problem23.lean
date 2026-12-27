/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Products of three large conjugacy classes in Alt(n) (Kourovka Notebook Problem 20.23)

Kourovka Notebook, Problem 20.23 (M. Garonzi, A. Maróti), marked solved in the 21st issue: is there
a constant `δ` with `0 < δ < 1` and an integer `N` such that whenever `A`, `B`, and `C` are
conjugacy classes in the alternating group `Alt(n)` each of size at least `|Alt(n)|^δ` with `n ≥ N`,
then `ABC = Alt(n)`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.GroupTheory.SparseCycleProduct.Size
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.GroupTheory.ProductThreeConjugacyClassesAlternatingKourovka20Problem23Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 20.23 (M. Garonzi, A. Maróti). UnsolvedMath
record UM-00701681 (`KOU-20.23`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`Alt(n)` is `alternatingGroup (Fin n)`; conjugacy classes are those of `Alt(n)` itself; `ABC` is the
pointwise product of sets; sizes are compared in `ℝ` with `x ↦ x^δ` the real power.
-/

open scoped Pointwise

/-- **Products of three large conjugacy classes in alternating groups (Kourovka 20.23).** The
statement that there are a real number $\delta$ with $0 < \delta < 1$ and a natural number $N$
such that for every $n \ge N$ and all conjugacy classes $A$, $B$, $C$ of the alternating group
$\mathrm{Alt}(n)$, each of size at least $|\mathrm{Alt}(n)|^{\delta}$, the product set $ABC$ is
all of $\mathrm{Alt}(n)$. -/
def productOfThreeLargeClassesIsAlternatingGroup : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A B C : ConjClasses (alternatingGroup (Fin n)),
      (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ δ ≤ Nat.card A.carrier →
      (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ δ ≤ Nat.card B.carrier →
      (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ δ ≤ Nat.card C.carrier →
      A.carrier * B.carrier * C.carrier = Set.univ

/--
**Three large conjugacy classes multiply to the whole alternating group.** There are a real number
$\delta$ with $0 < \delta < 1$ and a natural number $N$ such that for every $n \ge N$ and all
conjugacy classes $A$, $B$, $C$ of the alternating group $\mathrm{Alt}(n)$, each of size at least
$|\mathrm{Alt}(n)|^{\delta}$, the product set $ABC$ is all of $\mathrm{Alt}(n)$. This is the
positive answer to Kourovka Problem 20.23.

Dona (2025, Theorem 1.2) proves this with the size bound written as
$|\mathrm{Alt}(n)|^{1-\varepsilon}$ for a small $\varepsilon > 0$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 20.23 (M. Garonzi, A.
Maróti); resolution: D. Dona, Products of three conjugacy classes in the alternating group,
preprint, arXiv:2505.06012 (2025), Theorem 1.2: there are δ > 0 and n₀ such that for n ≥ n₀ any
three conjugacy classes of G = Alt(n) of size at least |G|^(1-δ) satisfy C₁C₂C₃ = G (a positive
answer to Problem 20.23 with exponent 1 - δ); the Kourovka Notebook (21st issue) marks 20.23 solved,
https://arxiv.org/abs/2505.06012.
-/
public theorem productOfThreeLargeClassesIsAlternatingGroup_holds :
    productOfThreeLargeClassesIsAlternatingGroup := by
  refine ⟨1 - 1 / (2 : ℝ) ^ 22, by norm_num, by norm_num, 2 ^ 40, ?_⟩
  intro n hn A B C ha hb hc
  obtain ⟨a, rfl⟩ := A.exists_rep
  obtain ⟨b, rfl⟩ := B.exists_rep
  obtain ⟨c, rfl⟩ := C.exists_rep
  have hs : 2 ^ 40 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hl : 1024 ≤ Fintype.card (Fin n) := le_trans (by decide : 1024 ≤ 2 ^ 40) hs
  apply Set.eq_univ_of_forall
  intro π
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := SparseCycleProduct.cover a b c π hl
    (SparseCycleProduct.sparse a hs ha) (SparseCycleProduct.sparse b hs hb)
    (SparseCycleProduct.sparse c hs hc)
  have mem {u v : alternatingGroup (Fin n)} (h : IsConj u v) :
      v ∈ (ConjClasses.mk u).carrier :=
    ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm
  exact Set.mem_mul.mpr ⟨x * y, Set.mem_mul.mpr ⟨x, mem hx, y, mem hy, rfl⟩, z, mem hz, he⟩

end MathlibExt.GroupTheory.ProductThreeConjugacyClassesAlternatingKourovka20Problem23Wanted
