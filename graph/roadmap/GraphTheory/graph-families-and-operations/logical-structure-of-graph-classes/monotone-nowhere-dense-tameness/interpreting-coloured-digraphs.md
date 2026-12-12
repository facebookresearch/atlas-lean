# Interpreting coloured digraphs in undirected graphs

For every class $\mathcal C$ of coloured digraphs in a fixed countable relational signature of arity at most two, there is a class $\mathcal G$ of simple undirected graphs in which $\mathcal C$ has a uniform first-order interpretation. Moreover, $\mathcal G$ is superflat if and only if the class of underlying graphs of $\mathcal C$ is superflat.

For each structure, the graph encoding marks its original vertices by attached four-cliques. It represents related pairs by short paths, with markers attached at the appropriate ends to distinguish directions. Pendant paths encode the indices of relation symbols; a separate marked component records nullary relations. The formulas for a given symbol depend on that symbol, not on the encoded structure. Thus a formula in the original language can be translated into a graph formula on the marked domain.

## Depends on

- [Monotone classes of coloured digraphs](monotone-classes.md)
- [Superflat graph classes](superflat-classes.md)

## Expansion

Give the domain formula and the decoding formulas for unary, binary (including loops) and nullary relations. Verify both directions of preservation of superflatness: arbitrarily large subdivided cliques at one fixed depth on either side must force arbitrarily large subdivided cliques at one fixed depth on the other. This requires controlling branch vertices in the attached markers as well as paths between original vertices.

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §4, Lemma 6 and Figure 1.
