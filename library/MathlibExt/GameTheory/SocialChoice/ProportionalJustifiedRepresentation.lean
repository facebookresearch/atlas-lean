/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import MathlibExt.GameTheory.SocialChoice.CohesiveGroup

/-!
# Proportional justified representation

An approval election has a finite set of `n` voters, a finite set `C` of candidates, an
approval ballot `A i ⊆ C` for each voter `i` and a committee size `k` with `1 ≤ k ≤ |C|`; a
committee is a set `W ⊆ C` with `|W| = k`. The committee provides proportional justified
representation (PJR) when, for every `ℓ` with `1 ≤ ℓ ≤ k`, the voters of every `ℓ`-cohesive
group (`cohesiveGroup`) approve, between them, at least `ℓ` members of `W`.

## Main definitions

* `ProvidesPJR A k hk hkC W`: `W` has `k` members and provides PJR for the ballots `A`.

## References

* [L. Sánchez-Fernández, E. Elkind, M. Lackner, N. Fernández, J. A. Fisteus, P. Basanta Val and
  P. Skowron, *Proportional Justified Representation*, AAAI 2017, read as arXiv:1611.09928v1
  (§5, Definition 3)][sanchezfernandez2017proportional]
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-- **Proportional justified representation.** Consider an approval election with a finite set
$N$ of $n$ voters, a finite set $C$ of candidates, approval ballots $A_i \subseteq C$ for
$i \in N$, and a committee size $k$ with $1 \le k \le \lvert C \rvert$. A set $W \subseteq C$
provides proportional justified representation (PJR) if $\lvert W \rvert = k$ and, for every
$\ell \in \{1, \dots, k\}$ and every $\ell$-cohesive group $N' \subseteq N$,

$$\Bigl\lvert W \cap \bigcup_{i \in N'} A_i \Bigr\rvert \ge \ell .$$

A group $N'$ of voters is $\ell$-cohesive when $\lvert N' \rvert \ge \ell n / k$ and at least
$\ell$ candidates are approved by every voter in $N'$ (cohesive groups in an approval
election). Every candidate is approved by every voter of the empty group, so the empty
group is $\ell$-cohesive exactly when there are no voters, and then no set provides PJR.

Source: [L. Sánchez-Fernández, E. Elkind, M. Lackner, N. Fernández, J. A. Fisteus,
P. Basanta Val and P. Skowron, *Proportional Justified Representation*, AAAI 2017, read as
arXiv:1611.09928v1 (§5, Definition 3; $\ell$-cohesive groups: §2, Definition
1)][sanchezfernandez2017proportional]. -/
def ProvidesPJR {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) (W : Finset C) :
    Prop :=
  W.card = k ∧ ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (N : Finset V),
    (cohesiveGroup A k hk hkC ℓ hℓ hℓk).1 N → ℓ ≤ (W ∩ N.biUnion A).card

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
