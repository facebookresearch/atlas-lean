/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.CohesiveGroup

/-!
# Extended justified representation

An approval election has a finite set of `n` voters, a finite set `C` of candidates, an
approval ballot `A i ⊆ C` for each voter `i` and a committee size `k` with `1 ≤ k ≤ |C|`; a
committee is a set `W ⊆ C` with `|W| = k`. The committee provides extended justified
representation (EJR) when, for every `ℓ` with `1 ≤ ℓ ≤ k`, every `ℓ`-cohesive group
(`cohesiveGroup`) has a voter who approves at least `ℓ` members of `W`.

## Main definitions

* `ProvidesEJR A k hk hkC W`: `W` has `k` members and provides EJR for the ballots `A`.

## References

* [H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
  Representation in Approval-Based Committee Voting*, Social Choice and Welfare 48(2) (2017),
  read as arXiv:1407.8269v4 (§5, Definition 2)][aziz2017justified]
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-- **Extended justified representation.** Consider an approval election with a finite set
$N$ of $n$ voters, a finite set $C$ of candidates, approval ballots $A_i \subseteq C$ for
$i \in N$, and a committee size $k$ with $1 \le k \le \lvert C \rvert$. A set $W \subseteq C$
provides extended justified representation (EJR) if $\lvert W \rvert = k$ and, for every
$\ell \in \{1, \dots, k\}$ and every $\ell$-cohesive group $N' \subseteq N$, some voter
$i \in N'$ satisfies $\lvert A_i \cap W \rvert \ge \ell$.

A group $N'$ of voters is $\ell$-cohesive when $\lvert N' \rvert \ge \ell n / k$ and at least
$\ell$ candidates are approved by every voter in $N'$ (cohesive groups in an approval
election). When there are no voters, the empty group is $\ell$-cohesive for every $\ell$ and no
set provides EJR; when there are voters, the empty group is not cohesive.

Source: [H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
Representation in Approval-Based Committee Voting*, Social Choice and Welfare 48(2) (2017),
read as arXiv:1407.8269v4 (§5, Definition 2)][aziz2017justified]. -/
def ProvidesEJR {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) (W : Finset C) :
    Prop :=
  W.card = k ∧ ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (N : Finset V),
    (cohesiveGroup A k hk hkC ℓ hℓ hℓk).1 N → ∃ i ∈ N, ℓ ≤ (A i ∩ W).card

/-- A set `W` provides EJR for the ballots `A` exactly when it has `k` members and, for every `ℓ`
with `1 ≤ ℓ ≤ k`, every `ℓ`-cohesive group has a voter who approves at least `ℓ` members of `W`.

Source: derived here. -/
theorem providesEJR_iff {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) (W : Finset C) :
    ProvidesEJR A k hk hkC W ↔
      W.card = k ∧ ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (N : Finset V),
        (cohesiveGroup A k hk hkC ℓ hℓ hℓk).1 N → ∃ i ∈ N, ℓ ≤ (A i ∩ W).card := by
  rw [ProvidesEJR]

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
