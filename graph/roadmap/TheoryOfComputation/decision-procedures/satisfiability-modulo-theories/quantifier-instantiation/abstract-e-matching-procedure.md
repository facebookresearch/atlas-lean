# Abstract E-matching procedure

An E-graph maintains the congruence closure of ground equations supplied one at a time by union operations. For a term $t$ in the E-graph, $\operatorname{class}(t)$ is its equivalence class there and $\operatorname{find}(t)$ is the representative of that class.

The abstract matcher $\operatorname{match}(p,t,S)$ takes a term $p$, a ground term $t$ in the E-graph and a set $S$ of partial substitutions with ground terms in the E-graph as values. It returns a set of substitutions by recursion on $p$:

- **Variable $x$.** For each $\beta\in S$ that does not bind $x$, return its extension by $x\mapsto t$. Also return each $\beta\in S$ that binds $x$ and satisfies $\operatorname{find}(\beta(x))=\operatorname{find}(t)$.
- **Constant $c$.** Return $S$ if $c\in\operatorname{class}(t)$ and the empty set otherwise.
- **Application $f(p_1,\ldots,p_n)$ with $n>0$.** For each $f(t_1,\ldots,t_n)$ in $\operatorname{class}(t)$, start with $S_0=S$ and set $S_i=\operatorname{match}(p_i,t_i,S_{i-1})$ for $i=1,\ldots,n$. Return the union of the resulting sets $S_n$ over those applications.

## Depends on

- [Instantiation patterns and ground substitutions](instantiation-patterns.md)
- [E-graphs](../../../../ComputerScience/programming-language-semantics/intermediate-representations/e-graphs-and-equality-saturation/e-graphs.md)
- [Congruence closure of ground equations](../congruence-closure-decides-conjunctions-of.md)

## Sources

- L. de Moura and N. Bjørner, [“Efficient E-matching for SMT Solvers”](https://leodemoura.github.io/files/ematching.pdf), CADE-21, LNCS 4603, 2007, pp. 183–198, §2 (the E-graph, classes and representatives) and §2.1, Figure 1 (the variable, constant and application clauses for an input set $S$).
