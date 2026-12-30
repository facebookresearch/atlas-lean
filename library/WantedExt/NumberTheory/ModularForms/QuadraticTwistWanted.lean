/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
public import MathlibExt.NumberTheory.ModularForms.CharacterTwist
public import MathlibExt.NumberTheory.ModularForms.FrickeGamma0
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0
public import MathlibExt.NumberTheory.ModularForms.QuadraticTwistTwistFunSlashFrickeGL

/-!
# Quadratic twists of weight-two newforms

Distinguish the finite sum of translates from the newform specified by its Hecke eigenvalues
outside a finite set. The level at which the sum transforms need not be the newform's level.

## References

The motivation is the quadratic twist formula in
[J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*
(§2.2, p. 313)][oesterle1985nombres] (not read; unverified). The targets below separate
Atkin–Lehner multiplicity one and the local eigenvalues from the remaining calculation with
`CuspForm.twistFun`; they are not attributed to that survey as separate results.
-/

open CongruenceSubgroup ModularFormClass
open scoped ModularForm

namespace CuspForm

/-- **Strong multiplicity one for weight-two newforms.** Let $M,N$ be positive integers.
Let $f,g$ be weight-two cusp forms for $\Gamma_0(M),\Gamma_0(N)$ respectively, each in the
new subspace (orthogonal to the old forms), with first Fourier coefficient $1$ and a Hecke
eigenvector at each prime not dividing its own level. Write $a_n$ for the coefficient of
$q^n$ at infinity, $q=e^{2\pi i z}$. If $a_p(f)=a_p(g)$ for all but finitely many primes $p$,
then $M=N$ and $f=g$ as functions on the upper half-plane. -/
public theorem_wanted IsGamma0Newform.eq_of_finite_qCoeff_prime_ne
    {M N : ℕ} [NeZero M] [NeZero N] {f : CuspForm (Gamma0 M) 2} {g : CuspForm (Gamma0 N) 2}
    (hf : IsGamma0Newform f) (hg : IsGamma0Newform g)
    (h : {p : ℕ | p.Prime ∧ qCoeff ⇑f p ≠ qCoeff ⇑g p}.Finite) :
    M = N ∧ ⇑f = ⇑g

/-- **Atkin–Lehner eigenvalue at a squarefree exact divisor.** Let $N=QR$ be a factorisation
into positive coprime integers with $Q$ squarefree. Let $f$ be a weight-two cusp form on
$\Gamma_0(N)$ orthogonal to the old forms, with $a_1(f)=1$ and $T_p f=a_p(f)f$ for every prime
$p\nmid N$, where $a_n$ is the coefficient of $e^{2\pi i n z}$ at infinity. For any integers
$a,b$ with $Qa-Rb=1$, set $W=\left(\begin{smallmatrix}Qa&b\\N&Q\end{smallmatrix}\right)$.
Then

$$ (f\mid_2 W)(z)=\frac{Q}{(Nz+Q)^2}f\left(\frac{Qa z+b}{Nz+Q}\right)
=\left(\prod_{p\mid Q}(-a_p(f))\right)f(z) $$

on the upper half-plane. The product is over prime divisors and is $1$ for $Q=1$;
$R$ need not be squarefree. -/
public theorem_wanted IsGamma0Newform.alSlash_of_squarefree
    {N Q : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : IsGamma0Newform f)
    (W : ModularForm.AtkinLehnerDatum N Q) (hQ : Squarefree Q) :
    ModularForm.alSlash W 2 ⇑f = (∏ p ∈ Q.primeFactors, -qCoeff ⇑f p) • ⇑f

end CuspForm
