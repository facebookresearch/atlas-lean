/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Serre's positivity conjecture. If `R` is a regular local ring
and `P`, `Q` are prime ideals with `dim(R/P) + dim(R/Q) = dim(R)`,
is the intersection multiplicity `χ(R/P, R/Q)` positive?
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped TensorProduct
open CategoryTheory

namespace MathlibExt.Algebra.SerrePositivityConjectureWanted

universe u

/-- The `i`-th Tor module of two `R`-modules. -/
noncomputable abbrev torModule (R : Type u) [CommRing R] (M N : ModuleCat.{u} R)
    (i : ℕ) : ModuleCat.{u} R :=
  ((CategoryTheory.Tor (ModuleCat.{u} R) i).obj M).obj N

/-- Serre's Tor--Euler intersection multiplicity: the alternating sum
of the lengths of the `Torᵢᴿ(M, N)` modules. -/
noncomputable def intersectionMultiplicity (R : Type u) [CommRing R]
    (M N : ModuleCat.{u} R) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.length R (torModule R M N i)).toNat

/-- Serre's positivity conjecture: over a regular
local ring, prime ideals whose quotient dimensions are complementary
and whose tensor product has finite length have strictly positive
Tor--Euler intersection multiplicity. -/
def conjecture : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (P Q : Ideal R),
      P.IsPrime →
      Q.IsPrime →
      IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) →
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R →
      0 < intersectionMultiplicity R (ModuleCat.of R (R ⧸ P))
        (ModuleCat.of R (R ⧸ Q))

/--
**Serre's positivity conjecture.** The statement that for every regular local ring `R` and all prime
ideals `P` and `Q` of `R` such that `(R ⧸ P) ⊗[R] (R ⧸ Q)` has finite length and
`ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R`, the integer
`intersectionMultiplicity R (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R (R ⧸ Q))` is positive. For
`M N : ModuleCat R`, `intersectionMultiplicity R M N` is
`∑ᶠ i : ℕ, (-1) ^ i * (Module.length R (torModule R M N i)).toNat`, where `torModule R M N i` is
`Torᵢᴿ(M, N)`.

Kurano and Roberts (2000, Introduction) write that Serre proved the positivity conjecture "for
equicharacteristic local rings and unramified rings of mixed characteristic, leaving open the case
in which R is a ramified regular local ring of mixed characteristic", and continue (reference
numbers omitted): "The vanishing conjecture was proven about ten years ago by Roberts and Gillet and
Soulé using K-theoretic methods. Recently, Gabber (see Berthelot, Hochster, or Roberts) proved the
nonnegativity conjecture using a recent result on resolution of singularities of de Jong." A proof
is claimed in the unrefereed preprint OpenAI, "Positivity of Serre's Intersection Multiplicity" (23
September 2026, released in the openai/math repository), Theorem 1.1, and, for prime ideals of a
ramified regular local ring of mixed characteristic, in the unrefereed preprint L. Ma, "A short
proof of Serre positivity", arXiv:2611.31796 (2026), Theorem 1.1.

Source: J.-P. Serre, Algèbre locale · Multiplicités, Lecture Notes in Math. 11, Springer, 1975,
https://doi.org/10.1007/978-3-540-37123-6; K. Kurano and P. C. Roberts, The positivity of
intersection multiplicities and symbolic powers of prime ideals, Compositio Math. 122(2) (2000),
165–182, https://doi.org/10.1023/A:1001741230307; OpenAI, Positivity of Serre's Intersection
Multiplicity (preprint, 23 September 2026), Theorem 1.1,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Positivity-of-Serres-Intersection-Multiplicity-September-23-2026/paper.pdf;
L. Ma, A short proof of Serre positivity, arXiv:2611.31796 (2026), https://arxiv.org/abs/2611.31796.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Algebra.SerrePositivityConjectureWanted
