# Non-archimedean local heights of Heegner divisors

Let $N>1$, let $K$ be an imaginary quadratic field whose discriminant $D$ is odd, prime to $N$ and a square modulo
$4N$, and let $H$ be its Hilbert class field. Write $h$ for the class number of $K$ and
$u=\#(\mathcal O_K^\times/\{\pm1\})$. For a [Heegner point](galois-and-atkin-lehner-action-on-heegner-points.md)
$x\in X_0(N)(H)$ of discriminant $D$, put $c=(x)-(\infty)$ and $d=(x)-(0)$. Let $\sigma\in\operatorname{Gal}(H/K)$
be the Artin image of the ideal class $\mathcal A$. For $m\ge1$ prime to $N$, use the Hecke correspondence $T_m$.

For each rational prime $p$, the sum of Néron's symbols $\langle c,T_m d^\sigma\rangle_v$ over places $v\mid p$
of $H$ is given by the [split](finite-local-heights/heegner-local-symbols-at-a-split-prime.md),
[inert](finite-local-heights/heegner-local-symbols-at-an-inert-prime.md) or [ramified](finite-local-heights/heegner-local-symbols-at-a-ramified-prime.md)
formula. If $r_{\mathcal A}(m)\ne0$, use the [tangent normalization](finite-local-heights/tangent-normalization-at-a-heegner-point.md)
at the common point $x$. In the normalization of I §4 (the global pairing over $H$ for twice a symmetric theta
divisor), the finite part of the Néron–Tate pairing is

$$
\sum_p\sum_{v\mid p}\langle c,T_m d^\sigma\rangle_v
=-u^2\sum_{0<n\le m|D|/N}\sigma'_{\mathcal A}(n)\,r_{\mathcal A}(m|D|-nN)
+hu r_{\mathcal A}(m)\log\frac{N}{m}.
$$

Here $r_{\mathcal A}(a)$ counts integral ideals in $\mathcal A$ of norm $a>0$, with $r_{\mathcal A}(0)=1/(2u)$.
For $n\ge1$ the weight is

$$
\sigma'_{\mathcal A}(n)=\sum_{d\mid n,\ d>0}\varepsilon_{\mathcal A}(n,d)\log\frac{n}{d^2}.
$$

For each such divisor $d$ factor $D=D_1D_2$ into discriminants with $|D_2|=\gcd(d,D)$, allowing a factor $1$.
Write $\varepsilon_{D_i}$ for the quadratic Dirichlet character of $D_i$ (trivial for $1$). The genus character
$\chi_{D_1,D_2}(\mathcal A)$ is $\varepsilon_{D_1}(\mathbf N\mathfrak a)=\varepsilon_{D_2}(\mathbf N\mathfrak a)$
for an integral ideal $\mathfrak a$ in $\mathcal A$ prime to $D$, with $\mathbf N$ the absolute norm. Then

$$
\varepsilon_{\mathcal A}(n,d)=
\begin{cases}
0 & \gcd(d,n/d,D)\ne1,\\
\varepsilon_{D_1}(d)\varepsilon_{D_2}(-Nn/d)\chi_{D_1,D_2}(\mathcal A) & \gcd(d,n/d,D)=1.
\end{cases}
$$

## Expansion

The remaining arithmetic step is the passage from the three prime sums to the logarithmic divisor sum.
Separate the ideal-class genus characters from the prime-by-prime evaluation of $\sigma'_{\mathcal A}(n)$
in IV (4.6)(b). Track the norm condition IV (4.2), $Nn+\mathbf N\mathfrak b\equiv0\pmod D$ for some integral
ideal $\mathfrak b$ in $\mathcal A$, in that calculation. The local inputs below include both the disjoint and common-point cases.

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](galois-and-atkin-lehner-action-on-heegner-points.md), for $x$ and $x^\sigma$
- [Hecke endomorphisms of the modular Jacobian](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for $T_m$
- [Theta series of an ideal class](../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md), for $r_{\mathcal A}$ and $u$
- [Quadratic Dirichlet character of a fundamental discriminant](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md), for the characters in the weight
- [The Néron–Tate height of an abelian variety](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md), for the canonical height concept; the sum here uses the local normalization over $H$
- [Néron's local symbol as an intersection of Heegner sections](finite-local-heights/neron-symbol-as-a-heegner-intersection.md), for the local normalization
- [The tangent normalization for a common Heegner point](finite-local-heights/tangent-normalization-at-a-heegner-point.md), for the extended symbol

## Proof depends on

- [Sum of Heegner local symbols over a split prime](finite-local-heights/heegner-local-symbols-at-a-split-prime.md)
- [Sum of Heegner local symbols over an inert prime](finite-local-heights/heegner-local-symbols-at-an-inert-prime.md)
- [Sum of Heegner local symbols over a ramified prime](finite-local-heights/heegner-local-symbols-at-a-ramified-prime.md)

V §1 combines these sums using IV (4.6)(b).

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  [author's copy](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF01388809/fulltext.pdf): I §§2–4,
  pp. 227–228, and §9, (9.1), p. 232; II §5, (5.3)–(5.4), p. 250; III §9, (9.1) and Propositions (9.2), (9.7)
  and (9.11), pp. 264–267; IV, notation on pp. 267–268, §2, p. 273, §3, (3.2), p. 277, and §4, (4.2), p. 282,
  (4.5)–(4.6), pp. 284–285; V §1, pp. 306–307, display for the finite part on p. 307.
