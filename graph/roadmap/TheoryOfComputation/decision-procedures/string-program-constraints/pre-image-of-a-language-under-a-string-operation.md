# Pre-image of a language under a string operation

Let $\Sigma$ be a finite alphabet, $r \ge 1$, and $f : (\Sigma^*)^r \to 2^{\Sigma^*}$ a nondeterministic partial string function, with graph $R_f = \{(w_1, \dots, w_r, w) : w \in f(w_1, \dots, w_r)\}$. The *pre-image* of a language $L \subseteq \Sigma^*$ under $f$ is the $r$-ary relation

$$
\mathrm{Pre}_{R_f}(L) = \{(w_1, \dots, w_r) \in (\Sigma^*)^r : \exists w \in f(w_1, \dots, w_r),\ w \in L\}.
$$

For a nondeterministic finite automaton $A$ over $\Sigma$, $\mathrm{Pre}_{R_f}(A)$ denotes $\mathrm{Pre}_{R_f}(L(A))$.

## Depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 3, the definition of $\mathrm{Pre}_{R_f}(L)$ after the condition RegMonDec and the notation $\mathrm{Pre}_{R_f}(A)$ before the condition RegInvRel.
