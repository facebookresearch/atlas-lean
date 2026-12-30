/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/RingTheory/Nullstellensatz.lean` (Mathlib):
Copyright (c) 2021 Devon Tuma. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Devon Tuma
-/

module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.RingTheory.Jacobson.Ring
import MathlibExt.RingTheory.Jacobson.LargeField

/-!
# The strong Nullstellensatz in infinitely many variables

Over an algebraically closed field `k` whose cardinality exceeds that of the set `σ` of variables,
the polynomials vanishing at every common zero in `σ → k` of a set `F` of polynomials are those
with a power in the ideal that `F` generates. Mathlib's
`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` covers finitely many variables.
-/

public section

open Cardinal

universe u v

namespace MvPolynomial

/-- **Strong Nullstellensatz in infinitely many variables.** Fix an algebraically closed field
$k$ and a set $\sigma$ of variables, possibly infinite, with $|\sigma| < |k|$. For a set $F$ of
polynomials in $k[\sigma]$, let $V(F)$ be the set of points $y \colon \sigma \to k$ at which every
$f \in F$ vanishes. Then the ideal `vanishingIdeal k (V(F))` of the polynomials vanishing at every
point of $V(F)$ equals the radical of $\langle F \rangle$, the ideal that $F$ generates: a
polynomial $g$ vanishes on $V(F)$ exactly when $g^e \in \langle F \rangle$ for some natural
number $e$.

Source: [G. Pogudin, T. Scanlon and M. Wibmer, *Solving difference equations in sequences:
universality and undecidability*, arXiv:1909.03239v2 (Lemma 4.3, Section 4.1,
p. 7)][pogudin2020solvingArxivV2], which derives it from the main theorem of S. Lang, *Hilbert's
Nullstellensatz in infinite-dimensional space*, Proceedings of the American Mathematical Society 3
(1952), 407–410 (not read; unverified); the article of Pogudin, Scanlon and Wibmer appeared in
Forum of Mathematics, Sigma 8 (2020), e33 (not read; unverified). -/
theorem vanishingIdeal_setOf_aeval_eq_zero_eq_radical_span_of_lift_mk_lt {k : Type u}
    {σ : Type v} [Field k] [IsAlgClosed k] (hcard : lift.{u} #σ < lift.{v} #k)
    (F : Set (MvPolynomial σ k)) :
    vanishingIdeal k {y : σ → k | ∀ f ∈ F, aeval y f = 0} = (Ideal.span F).radical := by
  -- Adapted from Mathlib's proofs of `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` and
  -- `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal`.
  obtain ⟨halg, hjac⟩ := Algebra.isAlgebraic_quotient_and_isJacobsonRing_of_lift_mk_lt
    (k := k) (S := MvPolynomial σ k) X (adjoin_range_X (R := k)) hcard
  have : IsJacobsonRing (MvPolynomial σ k) := hjac
  rw [← zeroLocus_span]
  refine le_antisymm ?_ (radical_le_vanishingIdeal_zeroLocus _)
  rw [(Ideal.span F).radical_eq_jacobson]
  refine le_sInf ?_
  rintro J ⟨hJF, hJ⟩
  obtain ⟨x, hx⟩ : ∃ x : σ → k, J = vanishingIdeal k {x} := by
    let _ : Field (MvPolynomial σ k ⧸ J) := Ideal.Quotient.field J
    have : Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ J) := halg J hJ
    let φ : (MvPolynomial σ k ⧸ J) →ₐ[k] k := IsAlgClosed.lift
    let x : σ → k := fun s => φ (Ideal.Quotient.mk J (X s))
    have hφ : aeval x = φ.comp (Ideal.Quotient.mkₐ k J) := by
      ext
      simp [x]
    refine ⟨x, ?_⟩
    ext p
    rw [mem_vanishingIdeal_singleton_iff, hφ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      map_eq_zero_iff φ φ.toRingHom.injective, Ideal.Quotient.eq_zero_iff_mem]
  refine hx.symm ▸ vanishingIdeal_anti_mono fun y hy p hp => ?_
  rw [← mem_vanishingIdeal_singleton_iff, Set.mem_singleton_iff.1 hy, ← hx]
  exact hJF hp

end MvPolynomial
