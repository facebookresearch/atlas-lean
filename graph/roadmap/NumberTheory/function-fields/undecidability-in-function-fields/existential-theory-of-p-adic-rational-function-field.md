# The existential theory of the rational function field over a p-adic field is undecidable

For every finite extension $K$ of $\mathbb{Q}_p$, for any prime $p$ including $p = 2$, the valuation ring of the $t$-adic valuation is existentially definable in the rational function field $K(t)$, and consequently the existential theory of $K(t)$ is undecidable.

Let $p$ be a prime and let $K$ be a $p$-adic field, that is, a finite extension of $\mathbb{Q}_p$. Let $K(t)$ be the field of rational functions in one variable over $K$, and let $v_t$ be the $t$-adic valuation on $K(t)$. The *existential theory* of $K(t)$ is the set of existential sentences true in $K(t)$, in the language of rings with a constant symbol for $t$, the language of the criterion below. Its sentences are finite strings, so the problem has finite inputs; equivalently it asks whether finitely many polynomial equations with coefficients in $\mathbb{Z}[t]$ have a common solution in $K(t)$.

**Theorem (Degroote–Demeyer).**

1. The relation $v_t(x) \ge 0$ is Diophantine in $K(t)$: there is an existential formula, with parameters from $K$, defining $\{ x \in K(t) : v_t(x) \ge 0 \}$.
2. Consequently the existential theory of $K(t)$ is undecidable.

Conventions: clause 2 follows from clause 1 by a criterion of Denef in the form given by Pheidas and Zahidi: if an existential formula $\psi(x)$ holds for every $x \in K_0(t)$ with $v_t(x) \ge 0$, where $K_0$ is the prime field, and implies $v_t(x) \ge 0$ for every $x \in K(t)$, then the existential theory of $K(t)$ is undecidable. Kim and Roush had proved the undecidability for rational function fields over subfields of $p$-adic fields with $p$ odd; the new case is $p = 2$, and the theorem concerns $p$-adic fields themselves rather than their subfields.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [The p-adic numbers](../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The quadratic reciprocity symbol for polynomials over a p-adic field](polynomial-quadratic-reciprocity-symbol.md)
- [Odd order at t obstructs simultaneous isotropy](odd-order-obstructs-simultaneous-isotropy.md)
- [The constant field is Diophantine in a p-adic rational function field](constants-diophantine-in-p-adic-kt.md)

## Expansion

The odd-order obstruction (Theorem 5.1) assumes a uniformizer $\pi$ and a constant $\gamma\ne 0$ for which $\langle 1,\pi\rangle\otimes\langle 1,-\gamma\rangle$ is anisotropic over $K$; the existence of such a $\gamma$ is a separate local quadratic-form input cited at the start of Section 5. The symbol is defined, but its reciprocity law (Theorem 3.6) and the Newton-polygon isotropy argument (Theorem 4.2 and Corollary 4.3) are separate steps. Theorem 5.2 uses that argument to obtain simultaneous isotropy after adding $ct^2$ to a rational function $h$ of order zero at $t$ and order at least $-2$ at infinity. This is a restricted isotropy result, not a converse to Theorem 5.1 for arbitrary functions of even order.

The parity and integrality steps remain to be linked. In Theorem 5.3 the substitution followed by the addition of $ct^2$ gives order zero for integral inputs and order one for poles; it is this distinction that allows Theorems 5.1 and 5.2 to test integrality. The use of parity in that test must be distinguished from an existential definition of even order on all nonzero rational functions. Proposition 5.4 supplies the Diophantine restriction $c\in K$, but the valuation-ring definition of Corollary 5.5 still requires the isotropy test and its translation into existential equations. Applying the undecidability criterion also requires accounting for the fixed coefficients $\pi$ and $\gamma$ in the language with the named constant $t$. The reduction from Hilbert's tenth problem over $\mathbb Z$ uses the Denef criterion as stated by Pheidas and Zahidi, quoted as Theorem 1.1: the existential predicate must include every element of the prime-subfield rational function field that is integral at $t$ and exclude every pole in $K(t)$.

## Sources

- Claudia Degroote and Jeroen Demeyer, *Hilbert's tenth problem for rational function fields over $p$-adic fields*, J. Algebra 361 (2012), 172–187, https://doi.org/10.1016/j.jalgebra.2012.03.039, read in the copy arXiv:1106.4912v1: clause 1 is Corollary 5.5 there, clause 2 is stated in its abstract and at the start of its Section 5, and the criterion is Theorem 1.1 of that version, quoted from Pheidas and Zahidi.
