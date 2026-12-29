/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroupShared
public import Mathlib.GroupTheory.Commutator.Basic
import MathlibExt.GroupTheory.BraidGroup.Classification

/-!
# Endomorphisms of the commutator subgroup of the braid group

For every $n \ge 5$, every nontrivial endomorphism of the commutator subgroup of the braid group
$B_n$ is bijective. This is part (b) of Kourovka Notebook, Problem 14.102 (not read; unverified).

The modules in `MathlibExt/GroupTheory/BraidGroup` show more: such an endomorphism is the
restriction of an automorphism of $B_n$ (`MathlibExt.GroupTheory.BraidGroup.GHom.exists_aut`).

UnsolvedMath record UM-00701086 (`KOU-14.102`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroupEndomorphismsKourovka14Problem102Wanted

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

/-- **Kourovka Problem 14.102(b): endomorphisms of the braid commutator subgroup.** The statement
that for every $n > 4$, every endomorphism of the commutator subgroup $[B_n, B_n]$ of the braid
group $B_n$ on $n$ strands other than the trivial endomorphism is bijective, that is, an
automorphism. Posed by V. Lin and V. Shpilrain. -/
def braidCommutatorEndomorphismAutomorphism : Prop :=
  ∀ n : ℕ, 4 < n → ∀ φ : commutator (BraidGroup n) →* commutator (BraidGroup n), φ ≠ 1 →
    Function.Bijective φ

/--
**Nontrivial endomorphisms of the braid commutator subgroup on five or more strands are
automorphisms.** For every $n > 4$, every endomorphism of the commutator subgroup $[B_n, B_n]$ of
the braid group $B_n$ on $n$ strands other than the trivial endomorphism is bijective, that is, an
automorphism.

This was proved by Kordek and Margalit for $n \ge 7$ and extended by Orevkov to all $n \ge 5$; the
Kourovka Notebook (21st issue) answers 14.102(b) "Yes".

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 14.102 (V. Lin; V. Shpilrain). Part (c)
is in the Archive of Solved Problems, answered "Yes" citing P. Linnell and T. Schick, J. Amer.
Math. Soc. 20 (2007), no. 4, 1003-1051 (every braid group is residually torsion-free
nilpotent-by-finite), with a comment of 2001 citing S. P. Humphries, Int. J. Algebra Comput. 11
(2001), no. 3, 363-373 (n < 7). Parts (a) and (b) are solved in the main list: (a) F. Castel,
Geometric representations of the braid groups, Astérisque 378 (2016) (n ≥ 6), and L. Chen,
K. Kordek and D. Margalit, Homomorphisms between braid groups, arXiv:1910.00712 (n = 5); (b)
S. Orevkov, Ann. Fac. Sci. Toulouse Math. 33 (2024), no. 1, 105-121, extending K. Kordek and
D. Margalit, Bull. London Math. Soc. 54 (2022), 95-111 (n ≥ 7).
-/
theorem braidCommutatorEndomorphismAutomorphism_holds :
    braidCommutatorEndomorphismAutomorphism := by
  intro n hn φ hφ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact BraidGroup.commutator_endomorphism_bijective (by omega) φ hφ

end MathlibExt.GroupTheory.BraidGroupEndomorphismsKourovka14Problem102Wanted
