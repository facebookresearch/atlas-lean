# Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions

Let $f = \sum_{n \ge 1} a_n(f) q^n$, $q = e^{2\pi i \tau}$, be a [normalized newform](oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$:
a newform of weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the Hecke operators $T_p$ for
$p \nmid N$, with $a_1(f) = 1$. Let $L(f, s) = \sum_{n \ge 1} a_n(f) n^{-s}$, continued to $\mathbb{C}$ through the
entire function $\Lambda(f, s) = N^{s/2} (2\pi)^{-s} \Gamma(s) L(f, s)$, and let $\varepsilon(f) \in \{\pm 1\}$ be the sign
with $f(-1/(N\tau)) = -\varepsilon(f) N \tau^2 f(\tau)$, so that $\Lambda(f, 2 - s) = \varepsilon(f) \Lambda(f, s)$. Oesterlé
(§1.4, p. 312) calls $\lambda$ multiplicative, with $\lambda(p) = -1$ for every prime $p$; the page takes
$\lambda$ completely multiplicative, as values fixed by $\lambda(p)$ alone require. Put
$L(f \otimes \lambda, s) = \sum_{n \ge 1} a_n(f) \lambda(n) n^{-s}$.

Suppose that $L(f, s)$ has a zero of order at least $3$ at $s = 1$. Let $K$ be an imaginary quadratic
field of discriminant $-d$ with $d > 4$, $d$ prime to $N$, and quadratic character
$\chi = \left(\frac{-d}{\cdot}\right)$, and suppose that $\chi(-N) = 1$, that is, by
[twists by quadratic characters](quadratic-twists-of-newforms/sign-of-a-quadratic-twist-of-conductor-prime-to-the-level.md), that the twist $f \otimes \chi$, a
normalized newform of weight $2$ and level $N d^2$, has sign $\varepsilon(f \otimes \chi) = \varepsilon(f)$. Put

$$\Psi(s) = L(f, s)\, L(f \otimes \lambda, s), \qquad G(s) = \frac{L(f \otimes \chi, s)}{L(f \otimes \lambda, s)}, \qquad M = \frac{N}{4\pi^2}.$$

Then $M$, $\Psi$ and $G$ satisfy the conditions (C1)–(C4) of
[Oesterlé's form of Goldfeld's criterion](../../quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion.md)
for $K$. Moreover, for every prime $p$ dividing $d$, the Euler factor $G_p$ of $G$ at $p$ satisfies
$G_p(1) = (1 + a_p(f) + p)/p$ and

$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}.$$

The page assumes $a_p(f) \in \mathbb Z$ for this bound.

## Remarks

**The source's claims beyond the statement above.** Oesterlé (§4.1, p. 319) prints $G_p(1) = 1 + a_p(f) + p$ and, using $a_p(f) \in \mathbb Z$ and $|a_p(f)| \le 2\sqrt p$, $|G_p(1)| \ge 1 + p - [2\sqrt p]$. He states this bound for $G_p(1)$ without dividing by $p$; the statement above divides by $p$ and normalises by $1 + p^{-1}$. Oesterlé (§2.1, p. 313) prints $\Lambda(f, 1 - s) = \varepsilon\Lambda(f, s)$; the statement above uses $\Lambda(f, 2 - s) = \varepsilon(f)\Lambda(f, s)$, the symmetry $s \mapsto 2 - s$ of his condition (C3) and of Gross–Zagier (7.1).

## Depends on

- [Is Gamma0 Newform](oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms
- [Hecke operator](hecke-operators/hecke-operator.md), for the eigenform condition
- [Kronecker symbol](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$
- [Prime number](../../primes-primality/prime-number.md), for $\lambda$ and the Euler factors
- [The twist of a weight-two newform by a quadratic character](quadratic-twists-of-newforms/twist-of-a-newform-by-a-quadratic-character.md), for $f \otimes \chi$
- [Level, coefficients and sign of a quadratic twist of conductor prime to the level](quadratic-twists-of-newforms/sign-of-a-quadratic-twist-of-conductor-prime-to-the-level.md), for the level $N d^2$ of $f \otimes \chi$ and $\varepsilon(f \otimes \chi)$, as $d$ is prime to $N$
- [Oesterlé's form of Goldfeld's class number criterion](../../quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion.md), for the conditions (C1)–(C4)

## Proof depends on

- [Euler product, Hecke eigenvalues and Fricke sign of a weight-two newform](newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign.md), for the properties of §2.1: the Euler product (2.1.1), the bound $|a_p(f)| \le 2\sqrt p$, the values of $a_p(f)$ for $p \mid N$, and the Fricke sign for squarefree $N$
- [Rapid decay of `Λ(f, ·)` in vertical strips](the-fricke-involution-on-modular-forms-of-level/rapid-decay-in-strips-completed-lfunctio.md), for the rapid decay of $\Lambda(f, s)$ in vertical strips
- [Functional equation of the $L$-function of a newform](../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-a-newform.md), for the continuation and functional equation of $\Lambda(f, s)$, whose sign $-\varepsilon$ there is $\varepsilon(f)$ here
- [Level, coefficients and sign of a quadratic twist of conductor prime to the level](quadratic-twists-of-newforms/sign-of-a-quadratic-twist-of-conductor-prime-to-the-level.md), for $f \otimes \chi$ and its sign (§2.2)
- [Coefficientwise bound for $L(f, s) L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/psi-coefficient-bound.md), for (C1) for $\Psi$
- [Coefficientwise bound for $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/g-coefficient-bound.md), for (C1) for $G$
- [Euler factors of $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/g-euler-factors.md), for (C2) and the factor $G_p$ at $p \mid d$
- [Completed product for Goldfeld's condition (C3) from a weight-two newform](newform-goldfeld-oesterle-conditions-proof/completed-product-condition-c3.md), for (C3)
- [Goldfeld's condition (C4) for $L(f, s) L(f \otimes \lambda, s)$](newform-goldfeld-oesterle-conditions-proof/condition-c4-for-newform.md), for (C4)
- [Bound for the Euler factor `G_p(1)` in Oesterlé's construction](../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-euler-factor-norm-div-ge.md), with $a = a_p(f)$, for the bounds on $|G_p(1)|/(1 + p^{-1})$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.4 (p. 312), §3 (p. 314), §4.1, Proposition 2 and the value of $G_p(1)$ (p. 319), §4.2 (p. 320) for the common-prime case not stated here, and §§2.1–2.3 (pp. 312–314) for the properties of newforms used, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, (7.1) (p. 231), for the functional equation $L^*(E, s) = \pm L^*(E, 2 - s)$, [https://doi.org/10.1007/BF01388809](https://doi.org/10.1007/BF01388809).
