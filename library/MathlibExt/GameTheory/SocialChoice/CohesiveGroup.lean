/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute

/-!
# Cohesive groups of voters in an approval election

In an approval election with `n` voters and committee size `k`, a group `N` of voters is
`ℓ`-cohesive, for `1 ≤ ℓ ≤ k`, when `|N| ≥ ℓ n / k` and at least `ℓ` candidates are approved by
every voter in `N`. Cohesive groups are the groups that the justified-representation axioms of
Aziz et al. protect.

## Main definitions

* `cohesiveGroup`: for `1 ≤ ℓ ≤ k`, the predicate that holds exactly at the `ℓ`-cohesive
  groups, with its specification.

## References

* [H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
  Representation in Approval-Based Committee Voting*, Social Choice and Welfare 48(2) (2017),
  read as arXiv:1407.8269v4 (§5, Definition 2)][aziz2017justified]
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

set_option linter.unusedVariables false in
/-- **Cohesive groups in an approval election.** Consider a finite set $V$ of $n$ voters, a
finite set $C$ of candidates, an approval ballot $A_i \subseteq C$ for each voter $i$, a
committee size $k$ with $1 \le k \le \lvert C \rvert$, and an integer $\ell$ with
$1 \le \ell \le k$. The predicate holds for a group $N \subseteq V$ of voters exactly when
$\lvert N \rvert \ge \ell n / k$ and at least $\ell$ candidates are approved by every voter in
$N$.

The size condition is stated as $\ell n \le k \lvert N \rvert$, which is equivalent since
$k \ge 1$. Common approvals are counted among all candidates, so every candidate counts as
approved by every voter of the empty group. For $\ell = 1$ the condition says that at least
$n / k$ voters share an approved candidate, which is the condition on groups of voters in
justified representation. Cohesiveness does not depend on any committee (committees are the
sets of $k$ candidates). The bounds on $k$ and $\ell$ are the source's setting; the predicate
does not use them.

Source: [H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
Representation in Approval-Based Committee Voting*, Social Choice and Welfare 48(2) (2017),
read as arXiv:1407.8269v4 (§5, Definition 2, for the conditions on the group of voters; §3,
Definition 1, for the case $\ell = 1$)][aziz2017justified]. -/
@[nolint unusedArguments]
def cohesiveGroup {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    {P : Finset V → Prop // ∀ N : Finset V,
      P N ↔ ℓ * Fintype.card V ≤ k * N.card ∧
        ℓ ≤ (Finset.univ.filter fun c => ∀ i ∈ N, c ∈ A i).card} :=
  ⟨fun N => ℓ * Fintype.card V ≤ k * N.card ∧
    ℓ ≤ (Finset.univ.filter fun c => ∀ i ∈ N, c ∈ A i).card, fun _ => Iff.rfl⟩

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
