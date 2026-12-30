/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Prime

/-!
# The pseudo-radical of a commutative ring

The pseudo-radical `pseudoRadical R` of a commutative ring $R$ with identity is the intersection of
its nonzero prime ideals.

## Implementation notes

The intersection is the infimum `⨅` in the complete lattice of ideals of `R`, taken over the ideals
`p` with `p.IsPrime` and `p ≠ ⊥`. Mathlib's `Ideal.IsPrime` includes properness (`p ≠ ⊤`), so the
intersection runs over proper prime ideals, and the condition `p ≠ ⊥` leaves out the zero ideal even
when it is prime. The infimum of the empty family is `⊤`, the whole ring, which is the value when
`R` has no nonzero prime ideal. Mathlib's `CommRing` includes the identity $1$.

## References

* [R. W. Gilmer, Jr., *The pseudo-radical of a commutative ring*][gilmer1966pseudo] (not read;
  unverified)
-/

@[expose] public section

namespace MathlibExt.RingTheory

/-- **Pseudo-radical of a commutative ring.** Let $R$ be a commutative ring with identity. An
element of $R$ belongs to the pseudo-radical $P^*(R)$ when it belongs to every nonzero prime ideal
of $R$:

$$
P^*(R) = \bigcap_{\mathfrak p \text{ prime},\ \mathfrak p \neq (0)} \mathfrak p.
$$

Prime ideals are proper, and the zero ideal is left out even when it is prime. When $R$ has no
nonzero prime ideal, for instance when $R$ is a field, the intersection is over no ideals at all,
and such an empty intersection is the whole ring: $P^*(R) = R$.

Source: [R. W. Gilmer, Jr., *The pseudo-radical of a commutative ring* (introduction, p. 276)
(not read; unverified)][gilmer1966pseudo]. -/
def pseudoRadical (R : Type*) [CommRing R] : Ideal R :=
  ⨅ (p : Ideal R) (_ : p.IsPrime) (_ : p ≠ ⊥), p

end MathlibExt.RingTheory
