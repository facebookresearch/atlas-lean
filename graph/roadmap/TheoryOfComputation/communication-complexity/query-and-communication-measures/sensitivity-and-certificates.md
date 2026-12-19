# Sensitivity, block sensitivity, and certificates

Let $f\colon\{0,1\}^n\to\{0,1\}$ be a total Boolean function, where $n$ may be zero.
For an input $x$ and a set $B$ of coordinates, let $x^B$ be the input obtained by flipping
exactly the bits in $B$.

- The **sensitivity at $x$**, $s(f,x)$, is the number of coordinates $i$ for which
  $f(x^{\{i\}})\ne f(x)$. The function's sensitivity $s(f)$ is the maximum over all $x$.
- The **block sensitivity at $x$**, $bs(f,x)$, is the largest size of a family of pairwise
  disjoint blocks $B$ for which $f(x^B)\ne f(x)$ for every member. The empty family is
  allowed, but the empty block cannot change the output. The function's block sensitivity
  $bs(f)$ is the maximum over all $x$.
- A **certificate at $x$** is a set $S$ of coordinates such that agreement with $x$ on $S$
  forces the value $f(x)$. The **certificate complexity at $x$**, $C(f,x)$, is the least
  cardinality of such a set, and $C(f)$ is the maximum over all $x$.

## Related topics

- [Output-specific certificate complexity](output-specific-certificate-complexity.md)
- [Decision-tree depth of a Boolean function](decision-tree-depth-and-degree-of-a-boolean.md)
- [CSLib's definitions of the pointwise and maximum measures](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Computability/QueryComplexity/Measures.lean)

## Sources

- H. Buhrman and R. de Wolf, [Complexity measures and decision tree complexity: a survey](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf), *Theoretical Computer Science* 288(1), 2002, pp. 21–43, §4.1, Definition 1, and §4.2, Definition 2.
