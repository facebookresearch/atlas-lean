# Resolution length for perfect matching on explicit highly unbalanced bipartite graphs

The linked Lean declaration is a statement only. The result is not proved here.

Fix real numbers $0 < \kappa < \tfrac32-\sqrt 2$ and $\varepsilon>0$. There exist a generator
$\mathrm{gen}$, positive real constants $c,C'',C,c'$ and a natural number $n_0$
such that for every integer $n\ge n_0$ there are a natural number $m$ and a bipartite graph
$G$ with $m$ left vertices and $n$ right vertices satisfying the conditions below.
Number each side from zero and write $N(i)$ for the set of right neighbors of left vertex $i$.

The same multi-stack Turing machine computes $\mathrm{gen}$ on every natural number given in
unary, in time polynomial in the unary input length. The output consists of two natural numbers
and a list of bit rows in the canonical bitstring encoding: numbers are binary, and each list
element and the first component of each pair occupy self-delimiting blocks.
On input $m+n$ the output is $(m,n,R)$, where $R$ has $m$ rows of $n$ bits, in increasing
row and column order, with $R_{ij}=1$ exactly when $j\in N(i)$.
There is no random sampling or probability qualifier on this family.

The size and left-degree bounds are

$$
2^{c n^\kappa}\le m\le 2^{C'' n^\kappa},\qquad
|N(i)|\le C(\log_2 m)^{1/\sqrt\kappa}\quad\text{for every left vertex }i.
$$

Every [resolution refutation](../../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)
$\pi$ of the perfect matching formula $\mathrm{PM}(G)$ has length

$$
|\pi|\ge\exp\!\left(c' n^{1-2\sqrt\kappa(2-\sqrt\kappa)-\varepsilon}\right).
$$

In $\mathrm{PM}(G)$ there is one Boolean variable for each edge $(i,j)$, with index $j^2+i$
if $i < j$ and $i^2+i+j$ otherwise. The clauses require, in order, at least one selected edge at each left
vertex, no two at a left vertex, no two at a right vertex and at least one at each right
vertex. Each distinct pair of incident edges contributes one clause of two negated variables.
The positive clause at a vertex without edges is empty.

A refutation is a list of clauses ending in the empty clause. Each line is an input clause,
a resolvent of two earlier lines or a weakening of an earlier line. To resolve on a variable,
remove all occurrences of its positive literal from a clause containing it and all occurrences
of its negative literal from a clause containing that literal, then concatenate the remainders.
Weakening retains every literal of the earlier clause. Length counts all lines, including inputs.

For $\kappa=1/16$ the degree bound becomes $O((\log m)^4)$ and the exponent of $n$ in the length bound becomes $1/8-\varepsilon$.

## Sources

- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020, [doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 27, §5.1, p. 28:21 (explicit construction and parameter bounds); clauses (1a)–(1d), p. 28:2; §2 for length (not read; unverified).
- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, TheoretiCS 4 (2025), Article 9, [doi:10.46298/theoretics.25.9](https://doi.org/10.46298/theoretics.25.9) (journal version). Corollary 5.7, p. 30, whose graphs come from Corollary 2.4, p. 12; the proof of Corollary 2.4 takes $m = 2^{\varepsilon' n^\kappa}$ for a small constant $\varepsilon' > 0$ (not read; unverified).
