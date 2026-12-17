# Two-query tests cannot separate odd majority from dictators

Fix a nonadaptive tester
that queries a Boolean function at two inputs using a finitely supported random seed. If every
coordinate dictator has rejection probability zero, so does majority on any odd-sized subset of
the coordinates. The two queried inputs may coincide and need not be independent.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 7.6, p. 196, asks for perfect acceptance of odd majorities by two-query tests with perfect dictator completeness. The nonadaptive finite-seed statement on arbitrary odd coordinate subsets, allowing coincident queries, is proved here.
