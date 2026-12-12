# Guessing disjuncts of the assertions on the last assigned variable preserves path feasibility

Let $S$ be a [symbolic execution](symbolic-executions-of-string-programs.md) over a finite alphabet $\Sigma$ with at least one assignment, let $y := f(x_1, \dots, x_r)$ be its last assignment, and let $\mathrm{assert}(g_1(\vec z_1)), \dots, \mathrm{assert}(g_s(\vec z_s))$, with $s \ge 0$ and $\vec z_i = (z_{i,1}, \dots, z_{i,\ell_i})$, be the assertions of $S$ in which $y$ occurs among the arguments. Suppose that each $g_i$ is a [recognisable relation](recognisable-relations.md) with a representation $(A^{(j)}_{i,1}, \dots, A^{(j)}_{i,\ell_i})_{1 \le j \le n_i}$, $n_i \ge 1$. For each choice $\vec j = (j_1, \dots, j_s)$ with $1 \le j_i \le n_i$, let $S'_{\vec j}$ be the symbolic execution obtained from $S$ by replacing, for every $i \in [s]$, the assertion $\mathrm{assert}(g_i(\vec z_i))$ with the assertions

$$
\mathrm{assert}(z_{i,1} \in L(A^{(j_i)}_{i,1})); \dots; \mathrm{assert}(z_{i,\ell_i} \in L(A^{(j_i)}_{i,\ell_i})).
$$

where $\mathrm{assert}(z \in L)$ is the assertion of the unary relation $L \subseteq \Sigma^*$ on $z$. Then $S$ is path-feasible if and only if $S'_{\vec j}$ is path-feasible for some choice $\vec j$. When $s = 0$, the only choice is the empty one and $S'_{\vec j} = S$.

## Depends on

- [Symbolic executions of string programs and path feasibility](symbolic-executions-of-string-programs.md)
- [Recognisable relations](recognisable-relations.md)

## Proof depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: proof of Theorem 3.5, the construction of $S'$ (its first two paragraphs) and the sentence "It is straightforward to verify that $S$ is path-feasible iff there is a nondeterministic choice resulting in $S'$ that is path-feasible".
