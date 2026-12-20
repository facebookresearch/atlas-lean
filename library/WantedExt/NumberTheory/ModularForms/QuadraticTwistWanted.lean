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

/-!
# Quadratic twists of weight-two newforms

Distinguish the finite sum of translates from the newform specified by its Hecke eigenvalues
outside a finite set. The level at which the sum transforms need not be the newform's level.

## References

The motivation is the quadratic twist formula in
[J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*
(§2.2, p. 313)][oesterle1985nombres] (not read; unverified). The targets below separate
Atkin–Lehner multiplicity one and the local eigenvalues from the two calculations with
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

/-- **The explicit quadratic twist at the least common multiple.** Let $N,d\ge 1$ be integers.
Let $f$ be a weight-two cusp form on $\Gamma_0(N)$ orthogonal to the old forms, with
$a_1(f)=1$ and $T_p f=a_p(f)f$ at each prime $p\nmid N$. Here $a_n$ is the coefficient of
$q^n$ at infinity, $q=e^{2\pi i z}$. Let $\chi$ be a primitive Dirichlet character modulo $d$
with values in $\{0,1,-1\}$, including the trivial character when $d=1$. Put
$L=\operatorname{lcm}(N,d^2)$ and $G=\sum_{u\bmod d}\chi(u)e^{2\pi i u/d}$.
There is a weight-two cusp form $h$ on $\Gamma_0(L)$ given by

$$h(z)=G^{-1}\sum_{u\bmod d}\chi(u) f(z+u/d).$$

It satisfies $a_n(h)=\chi(n)a_n(f)$ for every integer $n\ge 1$ and
$T_p h=\chi(p)a_p(f)h$ for every prime $p\nmid L$. This does not assert newness at $L$. -/
public theorem_wanted IsGamma0Newform.exists_twistFun_heckeTLin
    {N d : ℕ} [NeZero N] [NeZero d] {f : CuspForm (Gamma0 N) 2} (hf : IsGamma0Newform f)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ h : CuspForm (Gamma0 (Nat.lcm N (d ^ 2))) 2, ⇑h = twistFun 2 f χ ∧
      (∀ n : ℕ, 1 ≤ n → qCoeff ⇑h n = χ n * qCoeff ⇑f n) ∧
      ∀ (p : ℕ) (hp : p.Prime) (hpL : ¬ p ∣ Nat.lcm N (d ^ 2)),
        heckeTLin 2 hp hpL h = (χ p * qCoeff ⇑f p) • h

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

/-- **Fricke action on the sum of translates.** Let $N=AB$ and $d$ be positive integers with
$A$ coprime to $d$ and $B\mid d$. Let $f$ be a weight-two cusp form for $\Gamma_0(N)$ and
$\chi$ a primitive Dirichlet character modulo $d$ taking values in $\{0,1,-1\}$, including
the trivial character for $d=1$. For a function $h$ put

$$D_\chi h(z)=\frac{\sum_{u\bmod d}\chi(u)h(z+u/d)}{\sum_{u\bmod d}\chi(u)e^{2\pi i u/d}}.$$

For integers $a,b$ with $Aa-Bb=1$, there exists a weight-two cusp form $g$ on $\Gamma_0(N)$
given by $g(z)=A(Nz+A)^{-2}f((Aa z+b)/(Nz+A))$. With $L=Ad^2$, for all $z$ in the upper
half-plane,

$$\frac{1}{Lz^2}(D_\chi f)(-1/(Lz))=\chi(-A)(D_\chi g)(z).$$ -/
public theorem_wanted twistFun_slash_frickeGL
    {N A d : ℕ} [NeZero N] [NeZero A] [NeZero d] (f : CuspForm (Gamma0 N) 2)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (W : ModularForm.AtkinLehnerDatum N A) (hA : A.Coprime d) (hB : W.R ∣ d) :
    ∃ g : CuspForm (Gamma0 N) 2, ⇑g = ModularForm.alSlash W 2 ⇑f ∧
      twistFun 2 f χ ∣[(2 : ℤ)] ModularForm.frickeGL (A * d ^ 2) =
        χ (-(A : ZMod d)) • twistFun 2 g χ

end CuspForm
