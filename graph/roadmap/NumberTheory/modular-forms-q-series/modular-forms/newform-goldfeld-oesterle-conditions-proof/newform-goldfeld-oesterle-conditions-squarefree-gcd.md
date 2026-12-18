# Newforms satisfy Goldfeld's conditions when the level and the squared discriminant have a squarefree gcd

Let $f = \sum_{n \ge 1} a_n(f) q^n$ be a normalized newform of weight $2$ and level $N$, and let $L(f, s)$,
$\varepsilon(f)$, $\lambda$ and $L(f \otimes \lambda, s)$ be as in
[Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions](../newform-goldfeld-oesterle-conditions.md).
Suppose that $L(f, s)$ has a zero of order at least $3$ at $s = 1$. Let $K$ be an imaginary quadratic field of
discriminant $-d$ with $d > 4$ and quadratic character $\chi = \left(\frac{-d}{\cdot}\right)$, and suppose that
$\gcd(N, d^2)$ is squarefree and that the [twist](../quadratic-twist-of-newform.md) $f \otimes \chi$, a normalized
newform of weight $2$ and level $N_\chi = \operatorname{lcm}(N, d^2)$, has sign $\varepsilon(f \otimes \chi) = \varepsilon(f)$. Put

$$\Psi(s) = L(f, s)\, L(f \otimes \lambda, s), \qquad G(s) = \frac{L(f, s)\, L(f \otimes \chi, s)}{\Psi(s)} = \frac{L(f \otimes \chi, s)}{L(f \otimes \lambda, s)}, \qquad M = \frac{\sqrt{N N_\chi}}{4\pi^2 d}.$$

Then $M$, $\Psi$ and $G$ satisfy the conditions (C1)–(C4) of
[Oesterlé's form of Goldfeld's criterion](../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion.md)
for $K$. Moreover, for every prime $p$ dividing $d$, the Euler factor $G_p$ of $G$ at $p$ is

- $G_p(s) = 1 + a_p(f) p^{-s} + p^{1 - 2s}$ if $p \nmid N$;
- $G_p(s) = 1 + a_p(f) p^{-s}$ with $a_p(f) \in \{1, -1\}$ if $p \mid N$, in which case $p^2 \nmid N$;

and, when $a_p(f) \in \mathbb Z$,

$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}.$$

When $d$ is prime to $N$, $\gcd(N, d^2) = 1$, $N_\chi = N d^2$ and $M = N/4\pi^2$, and the statement is that of the
linked theorem for newforms.

## Remarks

**The source's claims beyond the statement above.** Oesterlé (§4.2, p. 320) extends the results of his §4.1 to every
imaginary quadratic field whose discriminant is not prime to $N$ but whose character satisfies
$\varepsilon(f \otimes \chi) = \varepsilon(f)$: his $\Psi$ has the Euler factors of $L(f \otimes \chi, s)$ at the primes $p$
with $p^2 \mid \gcd(N, d^2)$ and those of $L(f, s) L(f \otimes \lambda, s)$ at the other primes, with $G$ and $M$ as above.
When $\gcd(N, d^2)$ is squarefree there are no such primes, and his $\Psi$, $G$ and $M$ are those of the statement. He
notes that $M$ takes finitely many values as $K$ varies, and gives no proof beyond calling the changes minor.

## Depends on

- [Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions](../newform-goldfeld-oesterle-conditions.md), for the notation and the case of $d$ prime to $N$
- [Twists of weight-two newforms by quadratic characters](../quadratic-twist-of-newform.md), for $f \otimes \chi$, its level and its sign
- [Oesterlé's form of Goldfeld's class number criterion](../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion.md), for the conditions (C1)–(C4)
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$
- [Prime number](../../../primes-primality/prime-number.md), for the Euler factors

## Proof depends on

As $\gcd(N, d^2)$ is squarefree, the [twist](../quadratic-twist-of-newform.md) (its part 2) has level
$N_\chi = \operatorname{lcm}(N, d^2)$ and coefficients $a_n(f \otimes \chi) = a_n(f) \chi(n)$ for every $n \ge 1$. Write $X = p^{-s}$.

- [Euler product, Hecke eigenvalues and Fricke sign of a weight-two newform](weight-two-newform-euler-product-and-sign.md), for the Euler product (2.1.1) of $L(f, s)$, the reality of $a_p(f)$, $|a_p(f)| \le 2\sqrt p$, and $a_p(f) \in \{1, -1\}$ when $p \mid N$, $p^2 \nmid N$: with the coefficients of $f \otimes \chi$ and of $f \otimes \lambda$, $G_p = (1 + a_p X + p X^2)/(1 - \chi(p) a_p X + \chi(p)^2 p X^2)$ at $p \nmid N$ and $G_p = (1 + a_p X)/(1 - \chi(p) a_p X)$ at $p \mid N$, $a_p = a_p(f)$. For $p \mid d$, $\chi(p) = 0$, which gives the two factors of the statement; and $p \mid d$, $p \mid N$ forces $p^2 \nmid N$, as otherwise $p^2 \mid \gcd(N, d^2)$
- [Local polynomial factorizations for Goldfeld's condition (C2)](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/goldfeld-euler-factor-shape.md), with $\chi_p = \chi(p)$ and $a = a_p(f)$, for (C2)
- [Coefficientwise bound for $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$](g-coefficient-bound.md), for (C1) for $G$: its product, with $\alpha_p, \beta_p$ the normalized roots of $1 - a_p X + p X^2$ for $p \nmid N$ and $\alpha_p = a_p/\sqrt p$, $\beta_p = 0$ for $p \mid N$, is $G$, because the coefficients of $f \otimes \chi$ are $a_n(f) \chi(n)$ for every $n$
- [Coefficient bound $\Psi(s) \ll \zeta(2s - 1)^2$ for Satake pairs of local exponent $0$](psi-coefficient-bound.md) and [Goldfeld's condition (C4) for $L(f, s) L(f \otimes \lambda, s)$](condition-c4-for-newform.md), for (C1) for $\Psi$ and for (C4): $\Psi$ is the series of the theorem for $d$ prime to $N$ and does not depend on $K$; the decay in (C4) holds for this $M$ as for $N/4\pi^2$, as $|M^s| = M^{\operatorname{Re} s}$ is bounded in vertical strips
- [Functional equation of the $L$-function of a newform](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), [Fricke eigenvalue of a newform](../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md) and [Rapid decay of `Λ(f, ·)` in vertical strips](../the-fricke-involution-on-modular-forms-of-level/rapid-decay-in-strips-completed-lfunctio.md), for (C3), as in the [completed product for $d$ prime to $N$](completed-product-condition-c3.md): $\Psi G = L(f, s) L(f \otimes \chi, s)$ and $N^{s/2} N_\chi^{s/2} (2\pi)^{-2s} = d^s M^s$, so $d^s M^s \Gamma(s)^2 \Psi(s) G(s) = \Lambda(f, s) \Lambda(f \otimes \chi, s)$ with $\Lambda(g, s) = Q^{s/2} (2\pi)^{-s} \Gamma(s) L(g, s)$ for $g$ of level $Q$; the product is entire and of rapid decay, the product of the two signs is $\varepsilon(f) \varepsilon(f \otimes \chi) = 1$ in either sign convention, so it is invariant under $s \mapsto 2 - s$, and the zero of order at least $3$ of $L(f, s)$ at $s = 1$ is one of $\Lambda(f, s)$
- [Bound for the Euler factor `G_p(1)` in Oesterlé's construction](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-euler-factor-norm-div-ge.md), with $a = a_p(f)$, for the bound when $p \nmid N$; when $p \mid N$, $|G_p(1)|/(1 + p^{-1}) = (p + a_p)/(p + 1) \ge (p - 1)/(p + 1) = 1 - 2/(p + 1)$, and $\lfloor 2\sqrt p \rfloor \ge 2$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §4.2 (p. 320), with §4.1 and Proposition 2 (p. 319), the conditions (C1)–(C4) of §3 (p. 314) and §§2.1–2.2 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
