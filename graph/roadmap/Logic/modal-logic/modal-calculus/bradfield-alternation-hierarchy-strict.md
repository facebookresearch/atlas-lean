# Bradfield's strictness of the μ-calculus alternation hierarchy

The fixed-point alternation hierarchy of the modal mu-calculus is strict: for every n there is a formula of alternation depth n+1 that is not equivalent over transition systems to any formula of alternation depth n.

**Theorem (Bradfield, 1998).** For $n \ge 0$ let $\Sigma^\mu_n$ and $\Pi^\mu_n$ be the classes of modal $\mu$-calculus formulas (over one action and finitely many proposition letters) of alternation depth at most $n$ beginning with a least, respectively greatest, fixed point, in the syntactic alternation hierarchy of Niwiński. For every $n \ge 1$ there is a formula in $\Sigma^\mu_{n+1}$ that is not equivalent, over the class of all Kripke structures, to any formula in $\Sigma^\mu_n \cup \Pi^\mu_n$. The separating formulas can be taken to define the winning positions of parity games with $n+1$ priorities, and strictness holds already over finite Kripke structures.

## Expansion

Bradfield transfers the strictness of the arithmetic hierarchy, or of the hierarchy of fixed-point arithmetic, to the modal $\mu$-calculus: if the hierarchy collapsed at level $n$, the definitions of parity-game winning regions with more priorities would yield a collapse of an arithmetical hierarchy of fixed-point definable sets, contradicting the hierarchy theorem obtained by diagonalization. Later proofs (Arnold, Lenzi) use a diagonal game argument with Banach's fixed-point theorem on a metric space of trees.

Key unstated prerequisites needed before this node is ready for formalization:

- Niwiński's syntactic alternation hierarchy and the fixed-point alternation depth of $\mu$-calculus formulas
- Parity games with $n$ priorities and their $\mu$-calculus definability

## Depends on

- [Formulas of the modal μ-calculus](mu-formula.md)

## Proof depends on

- [Formulas of the modal μ-calculus](mu-formula.md)

## Sources

- J. C. Bradfield, "The modal mu-calculus alternation hierarchy is strict", Theoretical Computer Science 195(2) (1998), 133–153, [doi:10.1016/S0304-3975(97)00217-X](https://doi.org/10.1016/S0304-3975%2897%2900217-X) (main theorem).
