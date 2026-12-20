# Sum of Heegner local symbols over a split prime

Let $N>1$ and $K$ be imaginary quadratic of odd discriminant $D$ prime to $N$ and square modulo $4N$.
Let $x$ be a Heegner point of discriminant $D$ over the Hilbert class field $H$ of $K$, $\mathcal A$ an ideal
class of $K$, $\sigma$ its Artin image, and $T_m$ the [Hecke correspondence](multiplicity-in-a-hecke-divisor.md)
for $m\ge1$ prime to $N$. Put $c=(x)-(\infty)$ and $d=(x)-(0)$. Let $h$ be the class number of $K$ and $u=\#(\mathcal O_K^\times/\{\pm1\})$.
Use the [tangent normalization](tangent-normalization-at-a-heegner-point.md) when $r_{\mathcal A}(m)\ne0$.
If the rational prime $p$ splits in $K$, then

$$
\sum_{v\mid p}\langle c,T_m d^\sigma\rangle_v
=-u r_{\mathcal A}(m)h\,\operatorname{ord}_p(m/N)\log p.
$$

The sum is over places of $H$ and $\operatorname{ord}_p(p)=1$. This case includes $p\mid N$.

## Expansion

Separate the split-prime vanishing in III (7.1) for $r_{\mathcal A}(m)=0$ from the corrections for a common
point. For $p\nmid N$, (8.5)(3) uses nonnegative factors $k_{\mathfrak p},k_{\overline{\mathfrak p}}$ at the
two primes above $p$ in $K$ whose sum is $\operatorname{ord}_p(m)$; at $v\mid\mathfrak p$ the intersection
is $u r_{\mathcal A}(m) k_{\mathfrak p}$. For $p\mid N$, (8.6) gives intersection zero at $v$ dividing the
kernel annihilator and $-u r_{\mathcal A}(m)\operatorname{ord}_p(N)$ at $v$ dividing its conjugate. Give the
tangent calculation on the latter component and the residue-degree sum over each prime of $K$ in the proof of (9.2).

## Depends on

- [Multiplicity of a Heegner point in a Hecke divisor](multiplicity-in-a-hecke-divisor.md)
- [Néron's local symbol as an intersection of Heegner sections](neron-symbol-as-a-heegner-intersection.md)
- [The tangent normalization for a common Heegner point](tangent-normalization-at-a-heegner-point.md)
- [Theta series of an ideal class](../../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md), for $r_{\mathcal A}$ and $u$
- [Decomposition of primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)

## Proof depends on

- [The Heegner intersection as a sum of homomorphism counts](heegner-intersection-as-a-homomorphism-sum.md), for the ordinary reduction argument in III (7.1)
- [Components of a Hecke divisor over the unramified base](components-of-a-hecke-divisor.md), for the lifts at $p\mid m$
- [Reduction of Heegner sections at primes dividing the level](reduction-of-heegner-sections-at-the-level.md), for the alternatives in III (8.6)

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  III §7, Proposition (7.1), p. 261; §8, Propositions (8.5)(3) and (8.6), p. 264; §9, (9.1) and Proposition (9.2)
  with its proof, pp. 264–265.
