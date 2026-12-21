/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.BivariateLorentzian
public import MathlibExt.Combinatorics.Matroid.BasisLorentzian
public import MathlibExt.Combinatorics.Matroid.IndependenceLorentzian
public import MathlibExt.Combinatorics.Matroid.MConvex
public import MathlibExt.Combinatorics.StableLorentzian
public import WantedExt.Combinatorics.LorentzianPolynomialsWanted
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# The Lorentzian toolbox of Brändén and Huh

Basic results of P. Brändén and J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
821–891 (arXiv:1902.03719v8), stated for the space `L n d` of Lorentzian polynomials of degree
`d` in `n` variables defined in `MathlibExt.Combinatorics.LorentzianPolynomials`
(Definition 2.6 of the paper; by Theorem 2.25 it is the closure of the strictly Lorentzian
polynomials).

* `mem_L_comp_nonneg`: a nonnegative linear change of variables preserves the Lorentzian
  property (Theorem 2.10).
* `mem_L_mul`: so do products (the proof of Corollary 2.32).

In each closure statement the transformed polynomial is supplied as an element `g` of the target
space together with an equation for its underlying polynomial, so that no homogeneity proof is
needed in the statement.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open MvPolynomial Finsupp
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.Matroid.MConvex

/-- **Nonnegative linear changes of variables preserve Lorentzian polynomials** (Brändén and
Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), Theorem 2.10). If `f(w)` lies in
`L n d` and `A` is an `n × m` matrix with nonnegative entries, then `f(Av)` lies in `L m d`,
where `(Av)_i = ∑_j A i j v_j`. -/
theorem_wanted mem_L_comp_nonneg {n m d : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (f : H n d) (hf : f ∈ L n d) (g : H m d)
    (hg : g.1 = aeval (fun i => ∑ j, A i j • (X j : MvPolynomial (Fin m) ℝ)) f.1) :
    g ∈ L m d

/-- **Products of Lorentzian polynomials** (Brändén and Huh, *Lorentzian polynomials*, Ann. of
Math. 192 (2020), proof of Corollary 2.32). If `f` lies in `L n d` and `g` lies in `L n e`,
then `f g` lies in `L n (d + e)`. -/
theorem_wanted mem_L_mul {n d e : ℕ} (f : H n d) (hf : f ∈ L n d) (g : H n e) (hg : g ∈ L n e)
    (h : H n (d + e)) (hh : h.1 = f.1 * g.1) : h ∈ L n (d + e)

end MathlibExt.Combinatorics.LorentzianToolboxWanted
