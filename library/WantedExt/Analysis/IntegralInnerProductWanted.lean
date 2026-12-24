/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

namespace MathlibExt.Analysis.IntegralInnerProductWanted

/-- **Integral inner product on continuous functions.** For real $a < b$, the space
$L^2_{\mathrm{cont}}([a,b])$ has the complex vector space $C([a,b],\mathbb{C})$ of
continuous functions, with its usual pointwise operations, equipped with
$\langle f,g\rangle = \int_a^b \overline{f(t)}g(t)\,dt$ and the associated norm
$\|f\|_2 = \sqrt{\operatorname{Re}\langle f,f\rangle}
= \sqrt{\int_a^b |f(t)|^2\,dt}$. The inner-product core specifies the
positive-definite, conjugate-linear-in-the-first-argument pairing; its induced
norm is expressed directly as the square root of the real part of the self-pairing.
Integrals use Lebesgue measure. `Set.IccExtend` extends each function constantly
beyond the interval endpoints and agrees with it on $[a,b]$.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications
to Schrödinger Operators*, 2nd ed., AMS Graduate Studies in Mathematics 157,
§0.2, p. 14; §0.3, p. 21, (0.36)–(0.37), and pp. 23–24, (0.49),
https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=35. -/
def_wanted l2_cont (a b : ℝ) (hab : a < b) :
    {c : InnerProductSpace.Core ℂ C(Set.Icc a b, ℂ) //
      (∀ f g : C(Set.Icc a b, ℂ),
        c.inner f g = ∫ t in a..b,
          star (Set.IccExtend hab.le f t) * Set.IccExtend hab.le g t) ∧
      (∀ f : C(Set.Icc a b, ℂ),
        Real.sqrt (RCLike.re (c.inner f f)) =
          Real.sqrt (∫ t in a..b, ‖Set.IccExtend hab.le f t‖ ^ 2))}

end MathlibExt.Analysis.IntegralInnerProductWanted
