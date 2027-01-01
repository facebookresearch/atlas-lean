/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

namespace WantedExt.FieldTheory.CommonCompositeWanted

/-- **Common composite of two polynomials.** For a field $K$ and nonconstant
$f_1,f_2 \in K[x]$, the common-composite predicate holds for $h \in K[x]$ precisely
when $h$ is nonconstant and $h=u(f_1)=v(f_2)$ for some nonconstant $u,v \in K[T]$.
Here $u(f_i)$ denotes substitution of $f_i(x)$ for $T$.

Source: Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve,
*Polynomials with a common composite*, Israel Journal of Mathematics **174**
(2009), 93–117, §1; [arXiv:0707.1552v2](https://arxiv.org/pdf/0707.1552v2), p. 1. -/
def_wanted commonComposite (K : Type*) [Field K] (f₁ f₂ : Polynomial K)
    (_hf₁ : 0 < f₁.natDegree) (_hf₂ : 0 < f₂.natDegree) :
    {P : Polynomial K → Prop // ∀ h : Polynomial K,
      P h ↔ 0 < h.natDegree ∧ ∃ u v : Polynomial K,
        0 < u.natDegree ∧ 0 < v.natDegree ∧ h = u.comp f₁ ∧ h = v.comp f₂}

end WantedExt.FieldTheory.CommonCompositeWanted
