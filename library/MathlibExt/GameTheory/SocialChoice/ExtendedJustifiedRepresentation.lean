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
