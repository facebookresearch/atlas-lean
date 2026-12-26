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

* `mem_L_mul`: products of Lorentzian polynomials are Lorentzian (the proof of Corollary 2.32).

The product is supplied as an element `h` of the target space together with an equation for its
underlying polynomial, so that no homogeneity proof is needed in the statement.

Theorem 2.10, that a nonnegative linear change of variables preserves the Lorentzian property, is
proved as `mem_L_comp_nonneg` in `MathlibExt.Combinatorics.LorentzianNonnegSubstitution`; import
that module for it.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open MvPolynomial Finsupp
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.Matroid.MConvex

/-- **Products of Lorentzian polynomials** (Brändén and Huh, *Lorentzian polynomials*, Ann. of
Math. 192 (2020), proof of Corollary 2.32). If `f` lies in `L n d` and `g` lies in `L n e`,
then `f g` lies in `L n (d + e)`. -/
theorem_wanted mem_L_mul {n d e : ℕ} (f : H n d) (hf : f ∈ L n d) (g : H n e) (hg : g ∈ L n e)
    (h : H n (d + e)) (hh : h.1 = f.1 * g.1) : h ∈ L n (d + e)

end MathlibExt.Combinatorics.LorentzianToolboxWanted
