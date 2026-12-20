# Sum of Heegner local symbols over an inert prime

Let $N>1$ and $K$ be imaginary quadratic of odd discriminant $D$ prime to $N$ and square modulo $4N$.
Let $x$ be a Heegner point of discriminant $D$ over the Hilbert class field $H$ of $K$, $\mathcal A$ an ideal
class of $K$, $\sigma$ its Artin image, and $T_m$ the [Hecke correspondence](multiplicity-in-a-hecke-divisor.md)
for $m\ge1$ prime to $N$. Put $c=(x)-(\infty)$ and $d=(x)-(0)$. Let $h$ be the class number of $K$, $u=\#(\mathcal O_K^\times/\{\pm1\})$
and $\mathfrak n$ the ideal annihilating the kernel of the isogeny $x$. Use the
[tangent normalization](tangent-normalization-at-a-heegner-point.md) if $r_{\mathcal A}(m)\ne0$.

Suppose the rational prime $p$ is inert in $K$. Take an auxiliary prime $q$ splitting as
$(q)=\mathfrak q\overline{\mathfrak q}$ in $K$ with Legendre symbols

$$
\left(\frac{q}{\ell}\right)=\left(\frac{-p}{\ell}\right)\qquad(\ell\text{ prime},\ \ell\mid D).
$$

For $n>0$, let $\delta(n)=\prod_{\ell\mid\gcd(n,D),\ \ell\text{ prime}}2$. Write $\{\mathcal B\}$ for
the genus of an ideal class (its class modulo squares) and $R_{\{\mathcal B\}}(a)$ for the number of integral
ideals of norm $a$ in that genus. Ideals in the subscript stand for their classes. Then, summing over places
of $H$ and normalizing $\operatorname{ord}_p(p)=1$,

$$
\begin{aligned}
\sum_{v\mid p}\langle c,T_m d^\sigma\rangle_v
&=-hu r_{\mathcal A}(m)\operatorname{ord}_p(m)\log p\\
&\quad-u^2\log p\!\sum_{\substack{0<n<m|D|/N\\p\mid n}}
\operatorname{ord}_p(pn)\,r_{\mathcal A}(m|D|-nN)\,\delta(n)\,R_{\{\mathcal A\mathfrak q\mathfrak n\}}(n/p).
\end{aligned}
$$

## Expansion

Give the order and ideal description in III (9.3) for $B=K\oplus Kj$ with $j^2=-pq$. Separate the norm
calculation (9.4)–(9.6) from the count over all $v\mid p$. In (9.6) the two integral ideals
$\mathfrak c,\mathfrak c'$ satisfy $\mathbf N\mathfrak c+Np\mathbf N\mathfrak c'=m|D|$ with
$n=p\mathbf N\mathfrak c'$, where $\mathbf N$ is absolute norm. The sign count in the proof of (9.7)
uses the places related by ideal classes of order two.

## Depends on

- [Multiplicity of a Heegner point in a Hecke divisor](multiplicity-in-a-hecke-divisor.md)
- [Néron's local symbol as an intersection of Heegner sections](neron-symbol-as-a-heegner-intersection.md)
- [The tangent normalization for a common Heegner point](tangent-normalization-at-a-heegner-point.md)
- [Theta series of an ideal class](../../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md), for $r_{\mathcal A}$ and $u$
- [Decomposition of primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)
- [Legendre symbol](../../../congruences/power-residues-reciprocity/legendre-symbol-and-euler-s-criterion/legendre-symbol.md)

## Proof depends on

- [The Heegner intersection as a sum of homomorphism counts](heegner-intersection-as-a-homomorphism-sum.md)
- [Quaternionic criterion for lifting a Heegner homomorphism](quaternionic-lifting-criterion.md), for the depth count in III (7.4)(1)
- [Components of a Hecke divisor over the unramified base](components-of-a-hecke-divisor.md), for the correction at $p\mid m$

In III (7.4)(1) the weight of a quaternion $b$ counted up to sign is
$\tfrac12(1+\operatorname{ord}_p(\operatorname{nrd}(b_-)))$, with $b_-$ the $Kj$-part. For a common point,
III (8.5)(1) excludes $b_-=0$ and adds $\tfrac12 u r_{\mathcal A}(m)\operatorname{ord}_p(m)$ to the
intersection at each $v$. The residue field has order $p^2$.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  II §3, (3.14)–(3.17), pp. 246–247; III §3, p. 256 for $\mathfrak n$; III (7.4)(1), p. 262,
  (8.5)(1) and (9.1), p. 264, and §9, auxiliary prime through Proposition (9.7) and its proof, pp. 265–266.
