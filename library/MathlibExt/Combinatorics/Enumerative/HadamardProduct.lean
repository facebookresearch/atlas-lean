/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.RingTheory.MvPowerSeries.HadamardProduct

/-!
# The Hadamard product of multivariate formal power series

Multiplying the coefficients of two multivariate formal power series exponent vector by exponent
vector gives their Hadamard product.

## Main definitions

* `hadamardProduct`: for complex formal power series $F$ and $G$ in $d$ variables, with
  $d \ge 1$, the series $F \odot G$ with the coefficientwise products as coefficients, and its
  coefficient formula `coeff_hadamardProduct`. It is the case of complex series in $d$ variables
  of `MvPowerSeries.mvHadamardProduct`.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§2.1, p. 33, and §2.4.1, Example 2.31, p. 63)][pemantle2024acsv]
-/

@[expose] public section

namespace MathlibExt.Combinatorics

/-- **Hadamard product of multivariate formal power series.** Let $d \ge 1$, and let
$F = \sum_{r \in \mathbb{N}^d} a_r z^r$ and $G = \sum_{r \in \mathbb{N}^d} b_r z^r$ be formal power
series in $\mathbb{C}[[z_1, \dots, z_d]]$, where $z^r = z_1^{r_1} \cdots z_d^{r_d}$ for an exponent
vector $r = (r_1, \dots, r_d) \in \mathbb{N}^d$. Their Hadamard product $F \odot G$ is defined by
$(F \odot G)(z) = \sum_{r \in \mathbb{N}^d} a_r b_r z^r$: its coefficient at each exponent vector
$r$ is the product $a_r b_r$ of the coefficients of $F$ and $G$ at $r$. The hypothesis
$d \ge 1$, that there is at least one variable, is kept from the setting; the same formula
defines the Hadamard product of formal power series in any family of variables with coefficients
in any semiring, with no bound on $d$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.1, p. 33, and §2.4.1, Example 2.31, p. 63)][pemantle2024acsv]. -/
noncomputable def hadamardProduct (d : ℕ) (_hd : 1 ≤ d) (F G : MvPowerSeries (Fin d) ℂ) :
    MvPowerSeries (Fin d) ℂ :=
  MvPowerSeries.mvHadamardProduct F G

-- The coefficient of the Hadamard product at an exponent vector is the product of the
-- coefficients of the two series there.
@[simp]
theorem coeff_hadamardProduct (d : ℕ) (hd : 1 ≤ d) (F G : MvPowerSeries (Fin d) ℂ)
    (r : Fin d →₀ ℕ) :
    MvPowerSeries.coeff r (hadamardProduct d hd F G) =
      MvPowerSeries.coeff r F * MvPowerSeries.coeff r G :=
  rfl

end MathlibExt.Combinatorics
