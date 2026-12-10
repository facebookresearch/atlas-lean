# Shallow clique minors and shallow topological clique minors

For a class of simple undirected graphs, the following obstructions are equivalent:

- At some fixed depth $d$, cliques of arbitrarily large finite order occur as depth-$d$ minors of members.
- At some fixed depth $e$, cliques of arbitrarily large finite order occur as topological depth-$e$ minors of members.

In a topological depth-$e$ model each edge of the clique is represented by a path of at most $2e+1$ edges. The paths have distinct branch vertices as ends, have pairwise disjoint interiors, and meet no branch vertex in their interiors. The two depth bounds need not be the same.

One direction follows by splitting each path at a middle edge and assigning its two pieces to the endpoint branch sets. The resulting branch sets have radius at most $e$. The converse is the shallow-minor comparison of Nešetřil and Ossona de Mendez.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)

## Expansion

For the converse, derive from unbounded clique order at one fixed minor depth a bound on the topological depth independent of the target clique order. Merely extracting a subdivision of each finite clique without such a length bound does not establish the assertion.

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, Fact 1, last assertion (the comparison of Nešetřil and Ossona de Mendez).
