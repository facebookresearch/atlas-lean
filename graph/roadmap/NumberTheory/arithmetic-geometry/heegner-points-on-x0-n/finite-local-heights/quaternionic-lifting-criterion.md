# Quaternionic criterion for lifting a Heegner homomorphism

Let $x$ be a Heegner point of discriminant $D$ on $X_0(N)$ with $N>1$, $K$ imaginary quadratic of odd
discriminant $D$ prime to $N$ and square modulo $4N$, and $H$ its Hilbert class field. Let $\sigma$ be the
Artin image of an ideal class $\mathcal A$ of $K$. Fix $v\mid p$ in $H$ with $p$ inert or ramified in $K$,
and let $\mathfrak p$ be the unique prime above $p$ in $K$. Let $W$ be the completion of the maximal unramified
extension of $\mathcal O_{H_v}$, $\pi$ a uniformizer and $\underline x$ the section over $W$.

Use the endomorphism ring $R=\operatorname{End}_{W/\pi}(\underline x)$ of the reduced diagram, an order of
reduced discriminant $Np$ in the quaternion algebra $B$ over $\mathbb Q$ ramified at $p$ and infinity.
Reduction of the CM endomorphisms gives the embedding of $K$ in $B$. Write $b=b_++b_-$ for the decomposition
$B=K\oplus Kj$, where $j$ normalizes $K^\times$ and is outside $K^\times$. Write $\operatorname{nrd}$ for
reduced norm and $\mathbf N$ for absolute ideal norm.

For each $n\ge1$, viewed by reduction inside $R$, the endomorphism ring at depth $n$ is

$$
R_n=\operatorname{End}_{W/\pi^n}(\underline x)
=\{b\in R : D\operatorname{nrd}(b_-)\equiv0\pmod{p(\mathbf N\mathfrak p)^{n-1}}\}.
$$

For any ideal $\mathfrak a$ in $\mathcal A$ one has

$$
\operatorname{Hom}_{W/\pi^n}(\underline x^\sigma,\underline x)\simeq R_n\mathfrak a\subset B,
\qquad \deg(f)=\frac{\operatorname{nrd}(b)}{\mathbf N\mathfrak a}
$$

when the isogeny $f$ corresponds to $b$.

## Expansion

Separate the description of the supersingular endomorphism order, the endomorphism calculation for the
one-dimensional formal group of height two, and the passage back to the elliptic curves by the intersection
of endomorphism rings in the proof of III (7.3). For the Hom module, give the ideal description of the
Galois translate used there.

## Depends on

- [Galois and Atkin–Lehner action on Heegner points](../galois-and-atkin-lehner-action-on-heegner-points.md)
- [Homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md)
- [Decomposition of primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for $\mathfrak p$ and its norm
- [The quaternion algebra ramified at $p$ and infinity](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/quaternion-algebra-bp.md), for $B$ and reduced norm
- [Quaternion orders](../../../../Algebra/not-yet-classified/order/is-order.md), for $R$

## Proof depends on

- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for the CM action

The lifting argument in III (7.3) uses $p\nmid N$ to identify the two $p$-divisible groups of the diagram.
The additional deformation and endomorphism inputs are described under Expansion.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  III §4, (4.1)–(4.2), p. 257; III §7, the description of $R$ before (7.2), (7.2) and Proposition (7.3)
  with its proof, pp. 261–262.
