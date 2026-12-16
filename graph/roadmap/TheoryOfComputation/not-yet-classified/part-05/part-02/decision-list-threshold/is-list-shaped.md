# Decision-list trees

A binary decision tree has list shape if each internal query
has at least one immediate leaf child. Once the answer selects such a leaf, no later rule is
consulted.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.23, p. 87, defines the leaf-child shape in the decision-tree model of Definition 3.13, p. 73, which excludes repeated path queries. The shape definition used here also permits repeated queries.
