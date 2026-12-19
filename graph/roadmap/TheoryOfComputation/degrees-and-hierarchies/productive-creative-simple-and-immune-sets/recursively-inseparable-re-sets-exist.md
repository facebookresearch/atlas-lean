# Recursively inseparable recursively enumerable sets exist

There are two disjoint recursively enumerable sets $X, Y \subseteq \mathbb{N}$ that are [recursively inseparable](../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md): no total machine decides a set that contains $X$ and is disjoint from $Y$.

The page assumes that a set of natural numbers is *recursively enumerable* when, as a predicate on the natural numbers, it is [recognizable by a multi-stack machine](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Proof sketch

Let $\varphi_e$ be the partial recursive function with index $e$ in the standard numbering, and put $X = \{e : \varphi_e(e) \text{ is defined and equals } 0\}$ and $Y = \{e : \varphi_e(e) \text{ is defined and equals } 1\}$. The two sets are disjoint. Each is the domain of a partial recursive function (compute $\varphi_e(e)$ and stop when the value is the required one), so each is recursively enumerable. Suppose that a set $R$ with $X \subseteq R$ and $R \cap Y = \emptyset$ is decided by a total machine. Then its characteristic function is computable, so there is an index $e$ with $\varphi_e(x) = 1$ for $x \in R$ and $\varphi_e(x) = 0$ for $x \notin R$. If $\varphi_e(e) = 0$, then $e \in X \subseteq R$, so $\varphi_e(e) = 1$. If $\varphi_e(e) = 1$, then $e \in Y$, so $e \notin R$ and $\varphi_e(e) = 0$. Both cases are impossible.

## Depends on

- [Recursively inseparable sets](../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Standard enumeration of the recursively enumerable sets](enum-re.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- A. W. Miller, *Lecture notes in Recursion Theory*, University of Wisconsin, version of December 3, 2008, <https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf>: Section 8, Example 8.1, pp. 23–24, whose sets $K_0$ and $K_1$ are the sets $X$ and $Y$ above; the source gives the two sets without further argument, and the proof sketch is derived here. Recursively enumerable sets are Definition 7.1 and Proposition 7.3, pp. 19–20, and recursive sets Definition 7.4, p. 21.
