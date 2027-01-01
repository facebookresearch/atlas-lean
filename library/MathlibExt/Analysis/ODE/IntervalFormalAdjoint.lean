/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Formal adjoint on the unit interval
-/

@[expose] public section

open Set
open scoped ComplexConjugate

namespace SecondOrderODE

/-- **Formal adjoint of a second-order differential expression on $[0,1]$.**
For $a,b,c,u,v : \mathbb R \to \mathbb C$, write $Au = a u'' + b u' + c u$ and use the
pairing $\langle v,u\rangle = \int_0^1 \overline{v(x)} u(x)\,dx$, where the bar denotes complex
conjugation. The following formula is defined for arbitrary coefficients. When $a,b,c$ are
respectively $C^2$, $C^1$ and continuous on $[0,1]$, it gives the formal adjoint of $A$:

$$
A^\sharp v = (\overline a\,v)'' - (\overline b\,v)' + \overline c\,v.
$$

Each derivative is taken within $[0,1]$, one-sided at the endpoints and zero where it does
not exist. Outside the interval both derivative terms vanish, leaving $\overline{c(x)}v(x)$.
This expression imposes no boundary conditions and specifies no operator domain.

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
(§10.2, (10.4), Proposition 10.8, (10.5), pp. 249–251) (not read; unverified)][hunter2001applied].
-/
noncomputable def formalAdjoint (a b c v : ℝ → ℂ) (x : ℝ) : ℂ :=
  iteratedDerivWithin 2 (fun t => conj (a t) * v t) (Icc 0 1) x -
    derivWithin (fun t => conj (b t) * v t) (Icc 0 1) x + conj (c x) * v x

end SecondOrderODE
