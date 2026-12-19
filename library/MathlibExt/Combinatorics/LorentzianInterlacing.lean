/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Interlacing of stable polynomials

For stable polynomials $f$ and $g$ in $\mathbb{R}[w_1, \dots, w_n]$, Brändén and Huh write
$f \prec g$ when $g + w_{n+1} f$ is stable in $\mathbb{R}[w_1, \dots, w_n, w_{n+1}]$. Here
$\mathbb{R}[w_1, \dots, w_n]$ sits in $\mathbb{R}[w_1, \dots, w_{n+1}]$ by renaming variables along
`Fin.castSucc`, and $w_{n+1}$ is the variable `Fin.last n`.

## References

* P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, Section 2 (p. 11).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianPolynomialsWanted

namespace LorentzianPolynomials

/-- **Interlacing of stable polynomials.** Let $n$ be a natural number and let
$f, g \in \mathbb{R}[w_1, \dots, w_n]$ be stable polynomials. Write $f \prec g$ if the polynomial
$g + w_{n+1} f$ in $\mathbb{R}[w_1, \dots, w_n, w_{n+1}]$ is stable. The relation holds only
between stable polynomials: it includes the stability of $f$ and of $g$.

Source: P. Brändén and J. Huh, *Lorentzian polynomials*, arXiv:1902.03719v8, Section 2
(p. 11). -/
def Interlaces {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) : Prop :=
  IsStable f ∧ IsStable g ∧
    IsStable (MvPolynomial.rename Fin.castSucc g +
      MvPolynomial.X (Fin.last n) * MvPolynomial.rename Fin.castSucc f)

end LorentzianPolynomials

end MathlibExt.Combinatorics.LorentzianPolynomialsWanted
