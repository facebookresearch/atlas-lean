/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Localizing a residue field at a different prime

Let `m` be a maximal ideal and `p` a prime ideal of a commutative ring `R`, with `p ≠ m`. Then
the localization of the `R`-module `R ⧸ m` at the complement of `p` is the zero module.

## Main results

* `Ideal.subsingleton_localizedModule_quotient_of_ne`: for a maximal ideal `m` and a prime ideal
  `p ≠ m`, the localized module `LocalizedModule p.primeCompl (R ⧸ m)` is the zero module.

## References

* [A. Altman and S. Kleiman, *A Term of Commutative Algebra*][altman2013term]
  (not read; unverified).
-/

public section

namespace Ideal

/-- **A residue field vanishes upon localization at a different prime.** Let $R$ be a
commutative ring with identity, let $\mathfrak m$ be a maximal ideal of $R$, and let
$\mathfrak p$ be a prime ideal of $R$ with $\mathfrak p \ne \mathfrak m$. Regard $R/\mathfrak m$
as an $R$-module, with $r \in R$ acting by multiplication by its coset $r + \mathfrak m$. Then
the localization $(R \setminus \mathfrak p)^{-1}(R/\mathfrak m)$ of this module at the
multiplicative set $R \setminus \mathfrak p$ is the zero module: all of its elements are equal.

Source: as stated on the repository page *A residue field vanishes upon localization at a
different prime* (`residue-field-localization-vanishes.md` in
`localizing-a-finite-length-module-at-its-support` under
`graph/roadmap/RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules`), which
credits [Allen Altman and Steven Kleiman, *A Term of Commutative Algebra* (proof of Theorem
(19.3), p. 113, calculation of the localizations of
$R/\mathfrak m$)][altman2013term] (not read; unverified). -/
theorem subsingleton_localizedModule_quotient_of_ne {R : Type*} [CommRing R] {m p : Ideal R}
    [m.IsMaximal] [p.IsPrime] (h : p ≠ m) :
    Subsingleton (LocalizedModule p.primeCompl (R ⧸ m)) := by
  -- An element of `m` outside `p` acts as zero on `R ⧸ m`.
  obtain ⟨s, hsm, hsp⟩ : ∃ s ∈ m, s ∉ p := IsConcreteLE.not_le_iff_exists.mp fun hle =>
    h (IsMaximal.eq_of_le ‹_› IsPrime.ne_top' hle).symm
  refine LocalizedModule.subsingleton_iff.mpr fun x => ⟨s, hsp, ?_⟩
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
  rw [Algebra.smul_def, Quotient.algebraMap_eq, ← map_mul, Quotient.eq_zero_iff_mem]
  exact m.mul_mem_right y hsm

end Ideal
