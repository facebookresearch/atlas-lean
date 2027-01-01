/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Length
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Order.LiminfLimsup
import Batteries.Util.ProofWanted

open Filter
open scoped ENNReal

namespace MathlibExt.Algebra.LechMultiplicityConjectureForFlatLocalExtensionsWanted

/-- The (finite) Krull dimension of a Noetherian local ring, as a natural number. -/
noncomputable def localKrullDimension (R : Type*) [CommRing R]
    [IsLocalRing R] : ℕ :=
  (IsLocalRing.maximalIdeal R).height.toNat

/-- Hilbert--Samuel multiplicity at the maximal ideal, in its standard asymptotic form. -/
noncomputable def hilbertSamuelMultiplicity (R : Type*) [CommRing R]
    [IsLocalRing R] : ℝ≥0∞ :=
  limsup (fun n : ℕ =>
    (localKrullDimension R).factorial *
      (Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) : ℝ≥0∞) /
        (n : ℝ≥0∞) ^ localKrullDimension R) atTop

/-- Lech's conjectured inequality for every flat local extension of Noetherian local rings. -/
def statement : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S]
      [IsNoetherianRing R] [IsNoetherianRing S]
      [IsLocalRing R] [IsLocalRing S]
      (f : R →+* S),
      letI : Algebra R S := f.toAlgebra
      Module.Flat R S → IsLocalHom f →
        hilbertSamuelMultiplicity R ≤ hilbertSamuelMultiplicity S

/--
**Lech's conjecture.** The statement that for all Noetherian local rings `R` and `S` and every local
ring homomorphism `f : R →+* S` that makes `S` a flat `R`-module,
`hilbertSamuelMultiplicity R ≤ hilbertSamuelMultiplicity S`. Here `hilbertSamuelMultiplicity R` is
the `limsup`, as `n → ∞`, of `d ! * ℓ(R ⧸ 𝔪 ^ n) / n ^ d` in `ℝ≥0∞`, where `𝔪` is the maximal ideal
of `R`, `d` is the height of `𝔪` as a natural number and `ℓ` is the length of an `R`-module.

Ma (2017, abstract) writes that "Lech conjectured around 1960 that there should be a general
inequality e(R)≤e(S) on the Hilbert–Samuel multiplicities" for a flat local extension. In §1 of that
paper, Ma reports that Lech proved it when "dim R≤2" (Lech 1960) and when "S/𝔪S is a complete
intersection" (Lech 1960, 1964), that "it follows from results of" Herzog, Ulrich and Backelin "that
Lech's conjecture holds when the base ring R is a strict complete intersection", and that it "was
also proved when R is a three-dimensional ℕ-graded K-algebra generated over K by one forms for K a
perfect field of characteristic p>0" (Hanes 1999); his Theorem 1.2 proves it when `R` has equal
characteristic and dimension three, his Theorem 1.3 gives "e(R)≤max{1, d!/2^d}·e(S)" for `d = dim R`
in equal characteristic, and he writes that "to the best of our knowledge Lech's conjecture remains
open as long as dim R≥3". Ma (2023, abstract) writes that "In general the conjecture is wide open
when dim R>3, even in equal characteristic" and proves it "in all dimensions, provided (R,𝔪) is a
standard graded ring over a perfect field localized at the homogeneous maximal ideal". Meng (2026,
abstract) proves "that if (R,𝔪)→(S,𝔫) is a flat local extension of local rings with dim R=dim S, the
completion of S is the completion of a standard graded ring over a field k with respect to the
homogeneous maximal ideal, and the completion of 𝔪S is the completion of a homogeneous ideal, then
e(R)≤e(S)". A proof in general is claimed in the unrefereed preprint OpenAI, "Lech's multiplicity
conjecture" (23 September 2026, released in the openai/math repository), Theorem 1.1, and presented
in L. Ma's unrefereed, undated note "Lech's conjecture in all characteristics", Theorem 1.1.

Source: C. Lech, Note on multiplicities of ideals, Ark. Mat. 4(1) (1960), 63–86,
https://doi.org/10.1007/BF02591323; C. Lech, Inequalities related to certain couples of local rings,
Acta Math. 112 (1964), 69–89, https://doi.org/10.1007/BF02391765; J. Herzog, B. Ulrich and J.
Backelin, Linear maximal Cohen-Macaulay modules over strict complete intersections, J. Pure Appl.
Algebra 71(2–3) (1991), 187–202, https://doi.org/10.1016/0022-4049(91)90147-T; D. Hanes, Special
conditions on maximal Cohen-Macaulay modules, and applications to the theory of multiplicities,
Thesis, University of Michigan (1999), as cited by Ma (2017); L. Ma, Lech's conjecture in dimension
three, Adv. Math. 322 (2017), 940–970, https://doi.org/10.1016/j.aim.2017.10.032, abstract, §1 and
Theorems 1.2 and 1.3 (§1 and the theorems quoted from arXiv:1609.00095v3); L. Ma, Lim Ulrich
sequences and Lech's conjecture, Invent. Math. 231(1) (2023), 407–429,
https://doi.org/10.1007/s00222-022-01149-2, abstract; C. Meng, Strongly Lech-independent ideals and
Lech's conjecture, Trans. Amer. Math. Soc. 379(3) (2026), 1627–1647,
https://doi.org/10.1090/tran/9618, abstract (quoted from arXiv:2112.09849v3); OpenAI, Lech's
multiplicity conjecture (preprint, 23 September 2026), Theorem 1.1,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Lechs-multiplicity-conjecture-September-23-2026/paper.pdf;
L. Ma, Lech's conjecture in all characteristics (undated note), Theorem 1.1,
https://lquanma1019.github.io/Lech.pdf.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it. -/
theorem_wanted statement_holds : statement

end MathlibExt.Algebra.LechMultiplicityConjectureForFlatLocalExtensionsWanted
