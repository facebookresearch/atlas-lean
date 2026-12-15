# Symbolic executions of string programs and path feasibility

Let $\Sigma$ be a finite alphabet. A *symbolic execution* is a program

$$
S ::= y := f(x_1, \dots, x_r) \mid \mathrm{assert}(g(x_1, \dots, x_r)) \mid S; S
$$

with $r \ge 1$, in single static assignment form (each variable assigned at most once, and only after the variables it uses; arguments need not be distinct), where $f : (\Sigma^*)^r \to 2^{\Sigma^*}$ is a nondeterministic partial string function (a *string operation*: $f(w_1, \dots, w_r)$ is the set of its possible results, empty where $f$ is undefined), with graph

$$
R_f = \{(w_1, \dots, w_r, w) : w \in f(w_1, \dots, w_r)\} \subseteq (\Sigma^*)^r \times \Sigma^*,
$$

and $g \subseteq (\Sigma^*)^r$ is a string relation. Variables never assigned are the *inputs* of $S$. $S$ is *path-feasible* if some words for the inputs, and for each assignment $y := f(x_1, \dots, x_r)$ a value $y \in f(x_1, \dots, x_r)$ (which requires $f(x_1, \dots, x_r) \neq \emptyset$), make every assertion true, an assertion $\mathrm{assert}(g(x_1, \dots, x_r))$ being true when $(x_1, \dots, x_r) \in g$. The *path feasibility problem* asks whether a given symbolic execution is path-feasible.

## Depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 1 (the grammar (1), the problem of path feasibility after the example (2), and footnote 1 on the SSA form), Section 3 (the grammar (3), footnote 4, and the relation $R_f$ of an operation with $r \ge 1$ parameters, stated before the definition of $\mathrm{Pre}_{R_f}$).
