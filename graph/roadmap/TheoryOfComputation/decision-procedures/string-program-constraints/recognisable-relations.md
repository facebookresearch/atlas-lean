# Recognisable relations

Let $\Sigma$ be a finite alphabet and $r \ge 1$. An $r$-ary relation $R \subseteq (\Sigma^*)^r$ is *recognisable* if

$$
R = \bigcup_{i=1}^{n} L^{(i)}_1 \times \dots \times L^{(i)}_r
$$

for some $n \ge 1$ and regular languages $L^{(i)}_j \subseteq \Sigma^*$ ($i \in [n]$, $j \in [r]$). A *representation* of such an $R$ is a family $(A^{(i)}_1, \dots, A^{(i)}_r)_{1 \le i \le n}$ of nondeterministic finite automata over $\Sigma$ with $L(A^{(i)}_j) = L^{(i)}_j$ for all $i$ and $j$; the tuples $(A^{(i)}_1, \dots, A^{(i)}_r)$ are its *disjuncts* and the automata $A^{(i)}_j$ its *atoms*.

## Depends on

None.

## Remarks

The source's claims beyond the statement above. Example 3.2: "Let us consider the relation $|x_1| + |x_2| \ge 3$ where $x_1$ and $x_2$ are strings over the alphabet $\Sigma$. Although syntactically $|x_1| + |x_2| \ge 3$ is a length constraint, it indeed defines a recognisable relation." The paragraph after Example 3.2: "The equality binary predicate $x_1 = x_2$ is a standard non-example of recognisable relations" (Section 3).

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Definition 2.2 (finite-state automata), Definition 3.1, Example 3.2 and the paragraph after it, and the proof of Theorem 3.5 (representations with $n_i \ge 1$ disjuncts).
