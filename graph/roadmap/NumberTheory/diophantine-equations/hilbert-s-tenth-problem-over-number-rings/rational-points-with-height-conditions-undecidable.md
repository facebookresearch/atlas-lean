# Existence of rational points with height comparison conditions is undecidable

There is no algorithm that decides, for a system of polynomial equations over $\mathbb{Q}$ together with conditions comparing logarithmic heights of tuples of unknowns, whether it has a rational solution: the positive existential theory of $\mathbb{Q}$ with height comparison relations is undecidable.

For a rational number $q = a/b$ with $a, b$ coprime integers, its logarithmic height is $h(q) = \log \max\{|a|, |b|\}$. For a tuple $\mathbf{q} = (q_1, \dots, q_m) \in \mathbb{Q}^m$ with least common denominator $d \ge 1$, let

$$
h_m(\mathbf{q}) = \log \max\{ d, |d q_1|, \dots, |d q_m| \} ,
$$

so $h_1 = h$. For $m, n \ge 1$ define the height comparison relation $H_{m,n}$ on $\mathbb{Q}^m \times \mathbb{Q}^n$ by $H_{m,n}(\mathbf{x}, \mathbf{y})$ if and only if $h_m(\mathbf{x}) \le h_n(\mathbf{y})$. Let $\mathcal{L}_h$ be the language with constants $0, 1$, function symbols $+$ and $\times$, and relation symbols $=$ and $H_{m,n}$ for all $m, n \ge 1$, interpreted on $\mathbb{Q}$ in the obvious way.

**Theorem (Garcia-Fritz–Pasten–Vidaux).** The positive existential theory of $\mathbb{Q}$ in the language $\mathcal{L}_h$ is undecidable. Thus there is no algorithm that takes as input a system of polynomial equations with integer coefficients in unknowns ranging over $\mathbb{Q}$, together with height comparison conditions $H_{m,n}$ between tuples of polynomial expressions in the unknowns, and decides whether a rational solution satisfying these conditions exists.

Conventions: positive existential sentences are built from atomic formulas by conjunction, disjunction and existential quantification; the relation $\neq$ is positive existentially definable over any field in the language of rings, so inequalities may be used. Without the height relations this is Hilbert's tenth problem over $\mathbb{Q}$, whose decidability is open; the theorem shows that adding comparisons of heights, as in effective versions of results on rational points, already makes the problem undecidable.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Positive existential interpretation of one structure in another](positive-existential-interpretation.md)
- [Canonical height from the logarithmic height of the x-coordinate](canonical-height-from-x-coordinate.md)
- [Two rational heights add as a three-coordinate height](height-sum-via-product-coordinate.md)
- [Addition and consecutive squares define multiplication on the natural numbers](multiplication-from-consecutive-squares.md)

## Expansion

Theorem 1.1 requires a positive existential interpretation of $(\mathbb N;0,1,+,B,=)$ in $(\mathbb Q;\mathcal L_h)$, where $\mathbb N=\{0,1,2,\dots\}$ and $B(a,b)$ relates $k^2$ to $(k+1)^2$ for $k\in\mathbb N$. The linked multiplication lemma then gives the interpretation of the full semiring. The elliptic-curve inputs are the canonical-height properties in Proposition 2.2 and the data in Section 4.1: for $E:y^2=x^3+2$, the point $P_1=(-1,1)$ generates $E(\mathbb Q)\cong\mathbb Z$, the canonical height differs from the logarithmic x-coordinate height by less than $4$, and $D=200^2\widehat h(P_1)>30000$. The points $[200k]P_1$ have canonical heights $k^2D$ for $k\in\mathbb Z$. The coding argument needs the positive existential definitions of exact height equality and height addition (Lemmas 3.2–3.3), the bounded-error comparisons and the comparison detecting a strict height gap (Lemmas 3.4–3.7), and the definition and definability of the sets $X_n$ (Section 4.2 and Lemma 4.1). Lemmas 4.2–4.3 give the surjection $\theta:X_4\to\mathbb N$ with height error at most $16$ and uniqueness even within distance $15000$ of a multiple of $D$. Lemmas 4.5–4.7 give the definable pullbacks of $0$, $1$, equality, addition and $B$. The full interpretation must track that only $H_{m,n}$ with $1\le m,n\le 3$ are used, so the same restriction applies to the undecidability result. Finally, Proposition 2.1 supplies the computable, truth-preserving translation of positive existential sentences along the interpretation, transferring the undecidability of the natural-number semiring from the linked Davis–Putnam–Robinson–Matiyasevich theorem to the rational height structure.

## Sources

- Natalia Garcia-Fritz, Hector Pasten and Xavier Vidaux, *Effectivity for existence of rational points is undecidable*, J. Number Theory 276 (2025), 81–97, https://doi.org/10.1016/j.jnt.2025.01.023, read in the copy arXiv:2311.01958v2: the statement is Theorem 1.2 there, deduced from the interpretation of Theorem 1.1, with heights and $H_{m,n}$ defined in its introduction.
