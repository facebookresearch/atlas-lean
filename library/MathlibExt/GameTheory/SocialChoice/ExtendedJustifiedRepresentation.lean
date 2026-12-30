/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.CohesiveGroup

/-!
# Extended justified representation in approval elections

A committee has extended justified representation (EJR) when the following condition holds
at every level `ℓ` from one to the committee size. In each `ℓ`-cohesive group, some voter
approves at least `ℓ` members of the committee.

The candidates that make the group cohesive need not be elected. The voter who witnesses
representation may approve winners that other members of the group did not select.

## References

* [H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
  Representation in Approval-Based Committee Voting*, arXiv:1407.8269v4, 2016
  (§5, Definition 2, p. 14)][aziz2017justified].
-/

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-- **Extended justified representation (EJR).** For approval ballots `A` and a target size
`k` between one and the number of candidates, `W` is a committee of size `k` with EJR if every
`ℓ`-cohesive group has a member who approves at least `ℓ` candidates in `W`, for each `ℓ` from
one to `k`. A group is `ℓ`-cohesive if it contains at least the fraction `ℓ / k` of all voters
and its members agree on at least `ℓ` approved candidates.

This uses `cohesiveGroup` even for an empty electorate. In that case the empty group is
1-cohesive and has no member to witness representation, so no committee satisfies EJR.

Source: [H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified
Representation in Approval-Based Committee Voting*, arXiv:1407.8269v4, 2016
(§5, Definition 2, p. 14)][aziz2017justified]. -/
@[expose] public def IsEJRCommittee {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) (W : Finset C) :
    Prop :=
  W.card = k ∧ ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (N : Finset V),
    (cohesiveGroup A k hk hkC ℓ hℓ hℓk).1 N → ∃ i ∈ N, ℓ ≤ (A i ∩ W).card

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
