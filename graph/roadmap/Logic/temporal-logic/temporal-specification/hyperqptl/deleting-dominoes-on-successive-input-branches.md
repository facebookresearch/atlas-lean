# Deleting dominoes on successive input branches

Fix a finite list of pairs $(\alpha_j,\beta_j)$ of nonempty words over a finite alphabet $\Sigma$. Use one input bit $i$ and output propositions $O=(\Sigma\cup\dot\Sigma\cup\{\#\})^2$, with a disjoint dotted alphabet and a fresh padding symbol. A strategy gives its output at time $t$ from the input prefix of length $t$.

Define a relation $R(u,v)$ on pairs of traces. If the input of $u$ is not $0^k1^\omega$ for any $k\ge0$, impose no condition. Otherwise require the input of $v$ to be $0^{k+1}1^\omega$. Read the outputs of $u$ from time $k+1$ and of $v$ from time $k+2$, numbering both suffixes from zero. Impose the following conditions:

- In both suffixes each valuation is a singleton pair of undotted letters or padding, with each coordinate a finite word followed by $\#^\omega$. Write $(U_1,U_2)$ and $(V_1,V_2)$ for the finite words before padding.
- When $k=0$, require $U_1=U_2\ne\varepsilon$.
- Either all four words are empty, or there is a single index $j$ with $U_1=\alpha_j V_1$ and $U_2=\beta_j V_2$. Here the same index must work in both coordinates, but need not be unique.

One can compute a formula for $R$ using only Boolean operations, next and eventually on the two traces. A strategy $f$ satisfying $\forall u\in T_f\ \exists v\in T_f:\ R(u,v)$ exists exactly when the instance has a nonempty Post correspondence solution.

## Depends on

- [Realizability of HyperQPTL formulas](realizability-of-hyperqptl-formulas.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)

## Proof depends on

- [Successive input branches in the HyperLTL domino encoding](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-domino-branches.md)
- [Satisfaction of LTL formulas on ω-words](../../linear-temporal-logic/satisfies.md)

## Sources

Derived here. For the reduction problem, see B. Finkbeiner, C. Hahn, J. Hofmann and L. Tentrup, *Realizing ω-regular hyperproperties*, arXiv:2101.07161v1, §4.2, Theorem 4, pp. 16–18.
