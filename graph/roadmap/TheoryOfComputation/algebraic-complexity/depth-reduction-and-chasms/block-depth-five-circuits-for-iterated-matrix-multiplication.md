# Block depth-five circuits for iterated matrix multiplication

For every commutative semiring $K$, in particular every field, and every $n \ge 2$, there is a [homogeneous depth-five circuit](homogeneous-depth-five-circuits.md) over $K$ that computes [$\mathrm{IMM}_n$](iterated-matrix-multiplication-polynomial.md) and has size at most $B(n) = 2n^3 + r n^2 + r n^{t+1} + n^{r-1} + 1$, where $t = \lceil \sqrt n \rceil$ and $r = \lceil n/t \rceil$.

## Depends on

- [Iterated matrix multiplication polynomial](iterated-matrix-multiplication-polynomial.md)
- [Homogeneous depth-five circuits](homogeneous-depth-five-circuits.md)

## Proof sketch

Build the circuit by blocks of at most $t$ matrices, and account for leaves, partial entry sums and final products separately. Split $M_0 M_1 \cdots M_{n-1}$ into $r$ consecutive blocks of at most $t$ matrices each. The $n^3$ variables are the leaves, and each is the single input, with weight $1$, of its own bottom gate of degree $1$, which gives the term $2n^3$. Each entry of a block product is a sum, over index paths through the block, of monomials in single variables: the lower gates are these monomials, at most $n^2 \cdot n^{t-1}$ for each block and so at most $r n^{t+1}$ in all, and the middle gates are the $r n^2$ block entries. The upper gates are the $n^{r-1}$ products of block entries along the choices of indices at the block boundaries, from row $0$ to column $0$, and the output gate sums them, which gives the final $1$.

## Sources

- OpenAI, [`OAI.Problem335.exists_imm_circuit_le_upperGateBound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/UpperConstruction.lean#L52-L58), with the block circuit `immUpperCircuit` at block width $\lceil\sqrt n\rceil$ and its value and size theorems in the same file, and `upperGateBound` in [`OAI/Algebra/DepthFive/Basic.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/Basic.lean#L107-L116), at commit `3344da59991e` of the openai/math repository. The proof of `OAI.Problem335.main` uses this lemma through [`all_field_depth_five_upper_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/DepthFive/Bounds.lean#L25-L29). The development has no `sorry` and no axioms of its own, and its Comparator configuration [`ComparatorChallenges/DepthFive.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.json) checks `OAI.Problem335.main` against the challenge statement with the axioms `propext`, `Quot.sound` and `Classical.choice` only; the repository's [Comparator instructions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/README.md) describe the check.
