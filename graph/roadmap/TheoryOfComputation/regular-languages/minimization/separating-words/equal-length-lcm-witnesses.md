# An explicit pair of equal-length words that defeats small automata

Let $m\ge 1$ be an integer and let $L=\operatorname{lcm}(1,2,\ldots,m)$. No deterministic finite automaton with at most $m$ states separates the binary words

$$
0^{m-1}1^{m-1+L}\qquad\text{and}\qquad 0^{m-1+L}1^{m-1}.
$$

Here $a^j$ denotes $j$ copies of the letter $a$, including the empty word when $j=0$.

## Depends on

- [Separates](separates.md)

## Proof depends on

- [Functional graphs: transient depth, cycles and canonical cycle representatives](../../../../GraphTheory/directed-graphs/functional-graphs/functional-graph-transient-depth-and-cycles.md)

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, [“Remarks on Separating Words”](https://doi.org/10.1007/978-3-642-22600-7_12), DCFS 2011, pp. 147–157; [author version](https://arxiv.org/abs/1103.4513v1), §4, Theorem 1.
