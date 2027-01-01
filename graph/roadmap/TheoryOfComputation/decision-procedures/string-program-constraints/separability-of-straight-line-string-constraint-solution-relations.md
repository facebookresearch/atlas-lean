# Separability of straight-line string-constraint solution relations

Fix a finite alphabet $\Sigma$ and an ordered list of distinct string variables $x_1, \dots, x_n$. In the source-normal form used here, a *straight-line (SL) formula* is

$$
\Psi_0 \wedge \bigwedge_{i=1}^k (x_i, t_i) \in R(T_i),
$$

where $0 \le k \le n$, $\Psi_0$ is a conjunction of regular-membership constraints $x \in L(A)$, each $t_i$ is a concatenation of variables, each $T_i$ is a transducer, and every variable $x_j$ occurring in $t_i$ has $j > i$. Thus relational atoms may use nondeterministic transducers and concatenated inputs, but their output variables are distinct and ordered acyclically. The paper's syntax has no literal letters in the terms; a fixed word can instead be carried by a variable with a singleton regular-membership constraint.

For any string constraint $\Psi$ over these variables, its *solution relation* is

$$
L(\Psi) = \{(w_1, \dots, w_n) \in (\Sigma^*)^n : \Psi \text{ has a solution assigning } x_i = w_i \text{ for every } i\}.
$$

For a class $\mathcal S$ of $n$-ary relations, two SL formulas $\Psi_I$ and $\Psi_E$ over the same ordered variables are *$\mathcal S$-separable* if there is an $S \in \mathcal S$ such that $L(\Psi_I) \subseteq S$ and $S \cap L(\Psi_E) = \emptyset$. The two roles are ordered: the separator must contain the first solution relation and avoid the second. Such a separator is also called an interpolant; its existence implies that $\Psi_I \wedge \Psi_E$ is unsatisfiable.

## Depends on

- [String constraints with concatenation and transducers](string-constraints-with-concatenation-and-transducers.md)
- [Straight-line string constraints](straight-line-string-constraints.md)
- [Rational relations and transducers](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 2, "String Constraints" and "The Separability Problem" (SL syntax, solution relations and separability).
