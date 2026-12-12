# Eliminating the last assignment by a pre-image preserves path feasibility

Let $S'$ be a [symbolic execution](symbolic-executions-of-string-programs.md) over a finite alphabet $\Sigma$ with at least one assignment, let $y := f(x_1, \dots, x_r)$ be its last assignment, and suppose that the assertions of $S'$ in which $y$ occurs among the arguments are exactly the assertions $\mathrm{assert}(y \in L(A_1)), \dots, \mathrm{assert}(y \in L(A_m))$ of the unary relations $L(A_k)$ on $y$, with $m \ge 0$ and nondeterministic finite automata $A_1, \dots, A_m$ over $\Sigma$. Let

$$
L = L(A_1) \cap \dots \cap L(A_m),
$$

with $L = \Sigma^*$ when $m = 0$. Let $S''$ be obtained from $S'$ by deleting the assignment $y := f(x_1, \dots, x_r)$ and these $m$ assertions, and adding the assertion $\mathrm{assert}(\mathrm{Pre}_{R_f}(L)(x_1, \dots, x_r))$, which is true when $(x_1, \dots, x_r)$ lies in the [pre-image](pre-image-of-a-language-under-a-string-operation.md) $\mathrm{Pre}_{R_f}(L)$. Then $S''$ has one assignment fewer than $S'$, and $S'$ is path-feasible if and only if $S''$ is path-feasible.

## Depends on

- [Symbolic executions of string programs and path feasibility](symbolic-executions-of-string-programs.md)
- [Pre-image of a language under a string operation](pre-image-of-a-language-under-a-string-operation.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Example 5.2 (Section 5.1): "Let $- \in \Sigma$ and $f : \Sigma^* \to 2^{\Sigma^*}$ be the nondeterministic function mentioned in the introduction (see Figure 1) that nondeterministically outputs a substring delimited by -. Moreover, let $a, b$ be two distinct letters from $\Sigma \setminus \{-\}$, $L_1 = a(\Sigma \setminus \{-\})^*$, and $L_2 = (\Sigma \setminus \{-\})^* b$. Then $\mathrm{Pre}_{R_f}(L_1) \cap \mathrm{Pre}_{R_f}(L_2) = \dots$, which is different from $\mathrm{Pre}_{R_f}(L_1 \cap L_2) = \dots$. For instance, $a\text{-}b \in \mathrm{Pre}_{R_f}(L_1) \cap \mathrm{Pre}_{R_f}(L_2)$, but $a\text{-}b \notin \mathrm{Pre}_{R_f}(L_1 \cap L_2)$."

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: proof of Theorem 3.5, the construction of the product automaton $A$ from the set $\sigma$ and of $S''$ (its third and fourth paragraphs), and the sentences "moreover, $S'$ is path feasible iff $S''$ is path-feasible" and "Evidently, $S''$ has one less assignment than $S$"; Section 5.1, Example 5.2.
