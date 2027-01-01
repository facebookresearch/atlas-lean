/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Frattini
public import MathlibExt.GroupTheory.MinimalNormal

/-!
# Complements of abelian minimal normal subgroups

The Frattini subgroup determines whether a finite group splits over an abelian minimal normal
subgroup. Every maximal subgroup missing that normal subgroup is a complement.
-/

open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

namespace Subgroup

/-- **Complement criterion for abelian minimal normal subgroups.**
Let $G$ be a finite group and $A$ a nontrivial abelian normal subgroup of $G$.
Suppose the only normal subgroups of $G$ contained in $A$ are $\{1\}$ and $A$ itself.
Write $\Phi(G)$ for the intersection of the maximal proper subgroups of $G$.
A complement to $A$ is a subgroup $M$ of $G$ such that every element of $G$ has a unique
expression $am$ with $a \in A$ and $m \in M$. We allow $A = G$ and $M = \{1\}$.

Then $A$ has a complement in $G$ if and only if $A \nleq \Phi(G)$. Every maximal proper
subgroup $M$ of $G$ with $A \nleq M$ is a complement to $A$.

Source: I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92,
American Mathematical Society, 2008. -/
public theorem abelian_minimal_normal_complement_criterion {G : Type} [Group G] [Finite G]
    {A : Subgroup G} [IsMulCommutative A] (hA : IsMinimalNormal A) :
    ((∃ M : Subgroup G, A.IsComplement' M) ↔ ¬ A ≤ frattini G) ∧
      ∀ M : Subgroup G, IsCoatom M → ¬ A ≤ M → A.IsComplement' M := by
  have of_maximal : ∀ M : Subgroup G, IsCoatom M → ¬ A ≤ M → A.IsComplement' M := by
    intro M hM hmiss
    have hsup : A ⊔ M = ⊤ := hM.2 _ (right_lt_sup.mpr hmiss)
    -- A centralizes the intersection, and M normalizes it since A is normal.
    have hnormal : (A ⊓ M).Normal := by
      apply normalizer_eq_top_iff.mp
      refine eq_top_mono (sup_le ?_ ?_) hsup
      · apply le_trans _ (centralizer_le_normalizer _)
        exact le_centralizer_iff.mpr (inf_le_left.trans A.le_centralizer)
      · exact normal_subgroupOf_iff_le_normalizer_inf.mp (hA.1.subgroupOf M)
    have hinf : A ⊓ M = ⊥ :=
      (hA.2.2 _ hnormal inf_le_left).resolve_right (fun h => hmiss (inf_eq_left.mp h))
    have : A.Normal := hA.1
    exact isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf)
      (by rw [← normal_mul, hsup, coe_top])
  refine ⟨⟨?_, ?_⟩, of_maximal⟩
  · rintro ⟨M, hM⟩ hΦ
    have htop : M = ⊤ :=
      frattini_nongenerating (eq_top_mono (sup_le_sup_left hΦ M) hM.symm.sup_eq_top)
    rw [htop] at hM
    exact hA.2.1 (isComplement'_top_right.mp hM)
  · intro hΦ
    simp only [frattini, Order.radical, le_iInf_iff, not_forall] at hΦ
    obtain ⟨M, hM, hmiss⟩ := hΦ
    exact ⟨M, of_maximal M hM hmiss⟩

end Subgroup
