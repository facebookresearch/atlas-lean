/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The transcendence degree of the p-adic field is uncountable

## References

* P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
  Lemma 4.38, p. 148.
-/

namespace MetaMathlibExt
open Cardinal Set

/-- **The transcendence degree of the p-adic field over the rationals is uncountable.**
For every rational prime $p$, a transcendence basis for $\mathbb Q_p$ over $\mathbb Q$
has cardinality strictly larger than $\aleph_0$, the cardinality of the natural numbers.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Lemma 4.38, p. 148, asserts this uncountability. -/
public theorem padic_transcendence_degree_uncountable (p : ℕ) [Fact p.Prime] :
    Cardinal.aleph0 < Algebra.trdeg ℚ ℚ_[p] := by
  classical
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ ℚ_[p]
  rw [← hs.cardinalMk_eq_trdeg]; by_contra! h
  let := mk_le_aleph0_iff.mp h
  have hcount : Countable (MvPolynomial s ℚ) := mk_le_aleph0_iff.mp <|
    MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  let A := Algebra.adjoin ℚ (Set.range ((↑) : s → ℚ_[p]))
  have : Countable A := hs.1.aevalEquiv.surjective.countable
  have : Algebra.IsAlgebraic A ℚ_[p] := hs.isAlgebraic
  have allx : (Set.univ : Set ℚ_[p]).Countable := (Algebraic.countable A ℚ_[p]).mono
    (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)
  exact not_le_of_gt aleph0_lt_continuum ((continuum_le_cardinal_of_isOpen ℚ_[p]
    (isOpen_univ : IsOpen (Set.univ : Set ℚ_[p])) Set.univ_nonempty).trans allx.le_aleph0)

end MetaMathlibExt
