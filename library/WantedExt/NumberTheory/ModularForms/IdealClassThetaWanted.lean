/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers

/-! # Theta series of an ideal class -/

set_option autoImplicit false

open CongruenceSubgroup MetaMathlibExt UpperHalfPlane
open scoped NumberField nonZeroDivisors

namespace NumberField

/-- **Theta series of an ideal class.** Gross and Zagier state the following for an imaginary
quadratic field $K$ (a number field of degree two with no real places), with discriminant $D$ and
ring of integers $\mathcal O_K$. The order $u$ of $\mathcal O_K^\times/\{\pm 1\}$ is $3$ for
$D=-3$, $2$ for $D=-4$, and $1$ otherwise.

For an ideal class $A$ of $K$, let $r_A(n)$ count the nonzero integral ideals of norm $n$ in $A$
for $n>0$, and let $r_A(0)=1/(2u)$. On the upper half-plane put $q=e^{2\pi i z}$. Then

$$
\theta_A(z)=\sum_{n\ge 0}r_A(n)q^n
=\frac{1}{2u}+\sum_{\substack{\mathfrak a\in A\\\mathfrak a\text{ integral}}}q^{N(\mathfrak a)},
$$

with both series convergent. The resulting function is a weight-one modular form for
$\Gamma_1(|D|)$ with nebentypus the quadratic character $\varepsilon=(D/\cdot)$, viewed as
complex-valued.

Source: [B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*
(Chapter I, §3, p. 227 and §5, (5.2), p. 229)][gross1986heegner] (not read; unverified). -/
public theorem_wanted idealClassTheta_modular (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (A : ClassGroup (𝓞 K)) :
    let D := discr K
    let u := Nat.card ((𝓞 K)ˣ ⧸ Subgroup.zpowers (-1 : (𝓞 K)ˣ))
    let ideals := {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A}
    let norm (I : ideals) := Ideal.absNorm (I.1 : Ideal (𝓞 K))
    let r (n : ℕ) : ℂ :=
      if n = 0 then 1 / (2 * (u : ℂ)) else (Nat.card {I : ideals // norm I = n} : ℂ)
    let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
    let θ (z : ℍ) := ∑' n : ℕ, r n * q z ^ n
    let ε : DirichletCharacter ℂ D.natAbs :=
      (quadraticDirichletCharacter D (isFundamentalDiscriminant_discr hK)).exists.choose.ringHomComp
        (Int.castRingHom ℂ)
    u = (if D = -3 then 3 else if D = -4 then 2 else 1) ∧
    (∀ z : ℍ, Summable (fun n : ℕ ↦ r n * q z ^ n) ∧
      HasSum (fun I : ideals ↦ q z ^ norm I) (θ z - r 0)) ∧
    ∃ f : ModularForm (Gamma1 D.natAbs) 1, f.HasNebentypus ε ∧ ∀ z : ℍ, f z = θ z

end NumberField
