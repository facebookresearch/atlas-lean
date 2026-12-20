# PAC learning on subgraph-closed graph classes

Let $\mathcal C$ be a subgraph-closed class of simple undirected graphs. Every first-order definable concept class on $\mathcal C$ has bounded sample complexity in the realizable PAC model if and only if $\mathcal C$ is nowhere dense. For a fixed formula $\varphi(\bar x;\bar y)$ on $G\in\mathcal C$, the possible concepts are the sets of tuples $\bar a$ satisfying $\varphi(\bar a;\bar b)$ as $\bar b$ varies. The sample bound may depend on the formula and the desired error and confidence, but not on $G$.

## Proof

For a fixed formula, shattering $n$ tuples in a member is exactly an independence pattern of size $n$ for that formula. Thus dependence means a finite VC-dimension bound for each formula, uniform over members. A finite VC-dimension bound gives a uniform PAC sample bound; conversely, shattering arbitrarily large sets rules such a bound out already at fixed error and confidence. The equivalence for monotone graph classes identifies dependence here with nowhere density.

## Depends on

- [Monotone classes of coloured digraphs](monotone-classes.md)
- [Nowhere dense graph classes](nowhere-dense-classes.md)

## Proof depends on

- [The Adler–Adler equivalence for monotone graph classes](equivalence-for-monotone-classes.md)
- [Optimal sample complexity of realizable PAC learning](../../../../ComputerScience/machine-learning/pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/optimal-sample-complexity-of-realizable-pac-learning.md)
- [Shattering lower bound for PAC learning](../../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/shattering-lower-bound-for-pac-learning.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §5, Corollary 10 and the paragraph following it.
