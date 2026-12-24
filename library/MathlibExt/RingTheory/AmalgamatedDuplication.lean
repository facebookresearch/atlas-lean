/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Pullback

/-!
# The amalgamated duplication of a ring along an ideal

For an ideal $I$ of a commutative ring $R$, the amalgamated duplication $R \bowtie I$ is the
subring of $R \times R$ of the pairs $(x, y)$ with $y - x \in I$, with the $R$-algebra structure
given by the diagonal map $r \mapsto (r, r)$.

## Main definitions

* `Ideal.amalgamatedDuplication`: the amalgamated duplication $R \bowtie I$, as an $R$-subalgebra
  of $R \times R$.

## Implementation notes

The definition is Mathlib's pullback `AlgHom.pullback` of the quotient map $R \to R/I$ along
itself, so the pullback description holds by definition. Its underlying subring is Mathlib's
`RingHom.pullback` of `Ideal.Quotient.mk I` along itself
(`Ideal.toSubring_amalgamatedDuplication`), its membership condition is
`Ideal.mem_amalgamatedDuplication`, and its algebra map is the diagonal map
(`Ideal.coe_algebraMap_amalgamatedDuplication`).

## References

* [M. D'Anna and M. Fontana, *An amalgamated duplication of a ring along an ideal: the basic
  properties* (Lemma 2.4, p. 4; Proposition 2.6, p. 5; Proposition 3.1 and Remark 3.2,
  p. 9; Proposition 3.9, p. 15)][danna2007amalgamated]
-/

@[expose] public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- **Amalgamated duplication of a ring along an ideal.** Let $R$ be a commutative ring with
identity and $I$ an ideal of $R$. The amalgamated duplication $R \bowtie I$ is the subring of
$R \times R$ consisting of the pairs $(x, y)$ with $y - x \in I$. It is the pullback
$R \times_{R/I} R$ of the quotient map $R \to R/I$ along itself, and it is an $R$-subalgebra of
$R \times R$, whose $R$-algebra structure is given by the diagonal map $r \mapsto (r, r)$.

Source: [M. D'Anna and M. Fontana, *An amalgamated duplication of a ring along an ideal: the
basic properties* (Lemma 2.4, p. 4; Proposition 2.6, p. 5; Proposition 3.1 and Remark 3.2,
p. 9; Proposition 3.9, p. 15)][danna2007amalgamated], which defines the construction along an
$R$-submodule $E$ of the total ring of fractions of $R$ with $E \cdot E \subseteq E$, and takes
$E$ to be an ideal of $R$, assumed proper and nonzero there, in Proposition 3.1, Remark 3.2 and
Proposition 3.9; Proposition 3.9 gives the ring as the pullback of the diagonal map
$R/I \to R/I \times R/I$ along the quotient map $R \times R \to R/I \times R/I$. -/
def amalgamatedDuplication (I : Ideal R) : Subalgebra R (R × R) :=
  (Quotient.mkₐ R I).pullback (Quotient.mkₐ R I)

-- A pair `(x, y)` lies in the amalgamated duplication exactly when `y - x ∈ I`.
@[simp]
theorem mem_amalgamatedDuplication {I : Ideal R} {p : R × R} :
    p ∈ amalgamatedDuplication I ↔ p.2 - p.1 ∈ I := by
  rw [amalgamatedDuplication, AlgHom.mem_equalizer]
  simp only [AlgHom.coe_comp, Quotient.mkₐ_eq_mk, Function.comp_apply, AlgHom.fst_apply,
    AlgHom.snd_apply]
  rw [eq_comm, Quotient.eq]

-- The underlying subring is Mathlib's pullback of the quotient map along itself.
theorem toSubring_amalgamatedDuplication (I : Ideal R) :
    (amalgamatedDuplication I).toSubring = (Quotient.mk I).pullback (Quotient.mk I) :=
  rfl

-- The `R`-algebra structure is the diagonal map `r ↦ (r, r)`.
@[simp]
theorem coe_algebraMap_amalgamatedDuplication (I : Ideal R) (r : R) :
    (algebraMap R (amalgamatedDuplication I) r : R × R) = (r, r) :=
  rfl

end Ideal
