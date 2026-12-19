# Hilbert's tenth problem is undecidable for function fields over real and p-adic fields

Let $K$ be the function field of a smooth irreducible positive-dimensional variety over a field of characteristic zero. If $K$ is formally real, or if the constant field embeds in a finite extension of $\mathbb{Q}_p$ for an odd prime $p$, then the positive-existential theory of $K$ is undecidable, so Hilbert's tenth problem over $K$ has a negative answer.

Let $k$ be a field of characteristic zero and $V$ a smooth, positive-dimensional, quasiprojective, irreducible $k$-scheme with function field $K$. A field is *formally real* when $-1$ is not a sum of squares in it. The *positive-existential theory* of a ring $A$ is the set of true sentences $\exists x_1 \cdots \exists x_n \, \theta$ with $\theta$ built from equations by conjunction and disjunction; the source calls its undecidability a negative solution of Hilbert's tenth problem over $A$.

**Theorem (Moret-Bailly).**

1. Let $Q$ be a nonempty effective divisor on $V$ and let $A \subset K$ be the semilocal ring of $Q$, the intersection of the local rings at the maximal points of $Q$. Then the positive-existential theory of $A$ is undecidable: Hilbert's tenth problem over $A$ has a negative answer.
2. If $K$ is formally real, then the positive-existential theory of $K$ is undecidable.
3. If $k$ is a subfield of a finite extension of $\mathbb{Q}_p$ for some odd prime $p$, then the positive-existential theory of $K$ is undecidable.

In particular, in cases 2 and 3 there is no algorithm that takes a polynomial $F \in K[X_1, \dots, X_n]$ (from the admissible countable set of inputs) and decides whether $F$ has a zero in $K^n$. Conventions: in all three statements the positive-existential theory is taken in the language of rings augmented by a suitable set of constants, which the source says can be described explicitly.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [The field of p-adic numbers](../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Hilbert's tenth problem for formally real function fields](h10-for-formally-real-function-fields.md)

## Expansion

- Prove, by Denef's method for $k(t)$ with $k$ real as Moret-Bailly extends it, that for every smooth projective geometrically connected curve $C$ over a field $k$ of [characteristic](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) zero and every finite nonempty set $Q$ of closed points of $C$, with $A$ the semilocal ring of $C$ at $Q$, there are a subring $A_0 \subset A$ isomorphic to the local ring of $\mathbb{Q}[t]$ at $t$ and a Diophantine ring $\Lambda \subset A^2$ with constants from $A_0$ (a subset of $A^2$, [Diophantine](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md) with coefficients from $A_0$, with a ring structure whose addition and multiplication have Diophantine graphs and whose unit is a Diophantine element), isomorphic to $\mathbb{Z}$ (Moret-Bailly, 2005, Theorem 10.3).
- Prove, by the Kim–Roush argument over $p$-adic fields, that for every odd [prime](../../../NumberTheory/primes-primality/prime-number.md) $p$, every [subfield](../../../Algebra/rings-and-fields/subfield.md) $k$ of a finite extension of $\mathbb{Q}_p$ and every finitely generated transcendental extension $K$ of $k$, there is a Diophantine ring $\Lambda \subset K^d$ for some $d$, in the sense of the first step, isomorphic to $\mathbb{Z}$ (Moret-Bailly, 2005, Theorem 12.1).
- Prove that if a ring $\mathcal{O}$ contains, for some $n$, a Diophantine ring in $\mathcal{O}^n$ with constants from a subring $R$, in the sense of the first step, that is isomorphic to $\mathbb{Z}$, then the positive-existential theory of $\mathcal{O}$ in the language of rings with constants from $R$ is undecidable (Moret-Bailly, 2005, Section 2.7).

## Sources

- Laurent Moret-Bailly, *Elliptic curves and Hilbert's tenth problem for algebraic function fields over real and $p$-adic fields*, J. Reine Angew. Math. 587 (2005), 77–143, https://doi.org/10.1515/crll.2005.2005.587.77; Theorem 1.1 of arXiv:math/0409103v3 with Remarks 1.1.1 to 1.1.3, its parts being proved as Theorems 10.3, 11.2 and 12.1 there.
- Kirsten Eisenträger (Eisentraeger), *Hilbert's tenth problem for function fields of characteristic zero*, in: Model Theory with Applications to Algebra and Analysis, Cambridge University Press, 2008, pp. 237–254, https://doi.org/10.1017/CBO9780511735219.008, which presents Denef's theorem for $k(t)$ with $k$ formally real (Theorem 3.1 of arXiv:math/0610162v1).
