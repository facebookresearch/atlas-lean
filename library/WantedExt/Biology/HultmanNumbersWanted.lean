/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Hultman numbers and their generating functions -/

@[expose] public section

namespace WantedExt.Biology.HultmanNumbers

open MeasureTheory
open scoped BigOperators

/-- In the directed cycle graph of `p`, take a grey step and then a black step. The grey
successor is the cyclic rotation; the black predecessor is its conjugate by `p` extended to
fix the extra vertex `0`. -/
noncomputable def alternatingStep {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  let c := finRotate (n + 1)
  let p' := Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), p)
  p' * c⁻¹ * p'⁻¹ * c

/-- The alternating cycles, including those with just one grey edge, are the orbits of
one grey-then-black step. -/
def AlternatingCycles {n : ℕ} (p : Equiv.Perm (Fin n)) : Type :=
  Quotient (Relation.EqvGen.setoid fun i j => alternatingStep p i = j)

/-- Count permutations whose alternating-cycle quotient has cardinality `k`. -/
noncomputable def hultmanNumber (n k : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // Nat.card (AlternatingCycles p) = k}

/-- Let $S$ denote the unsigned Stirling numbers of the first kind. The Hultman number
$H(n,k)$ is $2S(n+2,k)/((n+1)(n+2))$ when the integer difference $n-k$ is odd,
and is zero otherwise.

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, Introduction, equation (1). They attribute the formula to Bóna and
Flynn, their reference [4], rather than proving it there. -/
theorem_wanted hultmanNumber_eq_stirlingFirst (n k : ℕ) :
    (hultmanNumber n k : ℚ) =
      if Odd ((n : ℤ) - (k : ℤ)) then
        2 * (Nat.stirlingFirst (n + 2) k : ℚ) / ((n + 1 : ℚ) * (n + 2 : ℚ))
      else 0

/-- The vertices of the black-grey gluing of a `2*n`-gon. Number the corners
counterclockwise; the `i`-th black arrow goes from `i` to `i+1` and the `j`-th grey
arrow goes from `-j` to `-(j+1)`, with both indices starting at zero. The pairing `p`
identifies the two tails and the two heads of each matched pair. The edge arrows agree,
so the boundary orientations of the paired sides are reversed. -/
def GluedVertices {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) : Type :=
  let corner (i : ℕ) : Fin (2 * n) := ⟨i % (2 * n), Nat.mod_lt _ (by omega)⟩
  Quotient (Relation.EqvGen.setoid fun u v => ∃ i : Fin n,
    (u = corner i.val ∧ v = corner (2 * n - (p i).val)) ∨
    (u = corner (i.val + 1) ∧ v = corner (2 * n - ((p i).val + 1))))

/-- The vertices of the orientable polygon gluing are in bijection with the alternating cycles
of the cycle graph. The left-hand type is the quotient of the actual polygon corners under
the side pairing, not a separate supplied vertex count.

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, Section "Polygon gluings", proof of Theorem 1. -/
theorem_wanted gluedVertices_equiv_alternatingCycles {n : ℕ} (hn : 0 < n)
    (p : Equiv.Perm (Fin n)) : Nonempty (GluedVertices hn p ≃ AlternatingCycles p)

/-- Count labelled genus-`g` polygon gluings. With `n` edges and one face, the Euler
characteristic `2-2*g` is equivalent to `V+2*g=n+1`. Only the `n=0` count uses the empty
combinatorial convention, with one genus-zero object. -/
noncomputable def gluingCount (n g : ℕ) : ℕ :=
  if hn : 0 < n then
    Nat.card {p : Equiv.Perm (Fin n) // Nat.card (GluedVertices hn p) + 2 * g = n + 1}
  else if g = 0 then 1 else 0

/-- The genus-filtered Hultman count, zero when the requested genus exceeds `n/2`. -/
noncomputable def genusCount (n g : ℕ) : ℕ :=
  if 2 * g ≤ n then hultmanNumber n (n + 1 - 2 * g) else 0

/-- The Hultman number with `n+1-2*g` alternating cycles counts the genus-`g`
black-grey gluings, with genus determined by Euler's formula.

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, Theorem 1, equation (2). -/
theorem_wanted genusCount_eq_gluingCount (n g : ℕ) : genusCount n g = gluingCount n g

/-- The Hultman polynomial `p_n`, whose coefficient in degree `n+1-2*g` is the
number of permutations with that many alternating cycles. -/
noncomputable def hultmanPolynomial (n : ℕ) : Polynomial ℤ :=
  ∑ g ∈ Finset.range (n / 2 + 1),
    Polynomial.C (genusCount n g : ℤ) * Polynomial.X ^ (n + 1 - 2 * g)

/-- The real coordinates of a complex `N` by `N` matrix, with `false` for the real
part of an entry and `true` for its imaginary part. -/
abbrev GinibreCoordinates (N : ℕ) := Fin N × Fin N × Bool → ℝ

/-- Assemble a complex matrix from its real and imaginary coordinates. -/
def ginibreMatrix {N : ℕ} (x : GinibreCoordinates N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => Complex.mk (x (i, j, false)) (x (i, j, true))

/-- The complex Ginibre measure in real coordinates: all coordinates are independent
centered normals with variance `1/2`, giving each complex entry normalized density
`π⁻¹ exp(-‖z‖²)`. -/
noncomputable def ginibreCoordinateMeasure (N : ℕ) : Measure (GinibreCoordinates N) :=
  Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 (1 / 2)

/-- The unnormalized trace of `X^n (Xᴴ)^n` evaluated in real coordinates. -/
noncomputable def tracePowerMoment {N : ℕ} (n : ℕ) (x : GinibreCoordinates N) : ℂ :=
  let X := ginibreMatrix x
  Matrix.trace (X ^ n * X.conjTranspose ^ n)

/-- The matrix integral of the unnormalized trace of `X^n (Xᴴ)^n` equals `p_n(N)`.
The integrand is integrable under the Ginibre probability measure, expressed here as
an integral over the real and imaginary entries.

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, Theorem 2, equations (3)–(5). -/
theorem_wanted hultmanPolynomial_eq_ginibre_moment (n N : ℕ) :
    Integrable (tracePowerMoment n) (ginibreCoordinateMeasure N) ∧
    (hultmanPolynomial n).eval₂ (Int.castRingHom ℂ) (N : ℂ) =
      ∫ x, tracePowerMoment n x ∂ginibreCoordinateMeasure N

/-- The exponential generating series of `p_n(N)` for a natural dimension `N`. -/
noncomputable def exponentialSeries (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (hultmanPolynomial n).eval₂ (Int.castRingHom ℚ) (N : ℚ) /
    Nat.factorial n

/-- The ordinary generating series of the genus-`g` counts: $H_g(x)=\sum_{n\ge0}h_g(n)x^n$,
where $h_g(n)$ is `genusCount n g`. -/
noncomputable def genusSeries (g : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (genusCount n g : ℚ)

/-- For $N$ a natural number let $F(x)$ be `exponentialSeries N`, the series with
$n$-th coefficient $p_n(N)/n!$. Then

$$(x^2 F(x)+(1+x)^N)(1-x)^N=1.$$

This states the closed form after clearing its denominators, so it is an identity of
formal power series without requiring division by the nonunit $x^2$.

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, equation (6) and Theorem 3(i). -/
theorem_wanted exponentialSeries_eq (N : ℕ) :
    let x : PowerSeries ℚ := PowerSeries.X
    (x ^ 2 * exponentialSeries N + (1 + x) ^ N) * (1 - x) ^ N = 1

/-- For $n\ge2$ and $g\ge0$, the fixed-genus counts $h_g(n)$ (`genusCount n g`)
satisfy

$$(n+2)h_g(n)=(2n+1)h_g(n-1)-(n-1)h_g(n-2)+n^2(n-1)h_{g-1}(n-2).$$

The count is zero for $2g>n$, and for $g=0$ the last term is zero. The assumption
$n\ge2$ keeps the source's indexing range; Lean's natural subtraction is defined
at smaller indices too.

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, Theorem 3(ii). -/
theorem_wanted genusCount_recurrence (n g : ℕ) (_hn : 2 ≤ n) :
    ((n : ℤ) + 2) * (genusCount n g : ℤ) =
      (2 * (n : ℤ) + 1) * (genusCount (n - 1) g : ℤ) -
        ((n : ℤ) - 1) * (genusCount (n - 2) g : ℤ) +
        (n : ℤ) ^ 2 * ((n : ℤ) - 1) *
          (if g = 0 then 0 else (genusCount (n - 2) (g - 1) : ℤ))

/-- The Hultman polynomials in the indeterminate $X$ have initial values $p_0=X$
and $p_1=X^2$. For $n\ge2$ they satisfy

$$(n+2)p_n=(2n+1)X p_{n-1}+(n-1)(n^2-X^2)p_{n-2}.$$

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, Theorem 3(iii). -/
theorem_wanted hultmanPolynomial_recurrence :
    hultmanPolynomial 0 = Polynomial.X ∧ hultmanPolynomial 1 = Polynomial.X ^ 2 ∧
      ∀ n : ℕ, 2 ≤ n →
        Polynomial.C ((n : ℤ) + 2) * hultmanPolynomial n =
          Polynomial.C (2 * (n : ℤ) + 1) * Polynomial.X * hultmanPolynomial (n - 1) +
          Polynomial.C ((n : ℤ) - 1) *
            (Polynomial.C ((n : ℤ) ^ 2) - Polynomial.X ^ 2) * hultmanPolynomial (n - 2)

/-- With $H_g$ the ordinary series of the genus-$g$ counts, $(1-x)H_0(x)=1$.
For every $g>0$ there is an integer polynomial $P$ such that

$$(1-x)^{1+4g}H_g(x)=P(x).$$

The coefficients $P_i$ vanish outside degrees $2g$ through $4g-2$, and

$$(g+1)P_{2g}=(2g)!,\qquad P_{4g-2}=1,\qquad
(2g+1)P(1)=\prod_{i=0}^{2g-1}(2i+1).$$

The last product is $(4g-1)!!$.

Source: N. Alexeev and P. Zograf, *Hultman numbers, polygon gluings and matrix integrals*,
arXiv:1111.3061v1, equation (7) and Theorem 3(iv). -/
theorem_wanted genusSeries_eq (g : ℕ) :
    let x : PowerSeries ℚ := PowerSeries.X
    (1 - x) * genusSeries 0 = 1 ∧
      (0 < g → ∃ P : Polynomial ℤ,
        (1 - x) ^ (1 + 4 * g) * genusSeries g =
          (P.map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
        (∀ i, i < 2 * g ∨ 4 * g - 2 < i → P.coeff i = 0) ∧
        ((g : ℤ) + 1) * P.coeff (2 * g) = (Nat.factorial (2 * g) : ℤ) ∧
        P.coeff (4 * g - 2) = 1 ∧
        (2 * (g : ℤ) + 1) * P.eval 1 =
          ∏ i ∈ Finset.range (2 * g), (2 * (i : ℤ) + 1))

end WantedExt.Biology.HultmanNumbers
