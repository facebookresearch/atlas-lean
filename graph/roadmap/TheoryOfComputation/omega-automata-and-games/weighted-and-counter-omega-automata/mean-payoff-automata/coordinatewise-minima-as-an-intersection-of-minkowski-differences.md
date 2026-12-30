# Coordinatewise minima as an intersection of Minkowski differences with orthant faces

A point is the coordinatewise minimum of finitely many points of a set exactly when, for each coordinate, the set has a point that agrees with it in that coordinate and is at least as large in every other.

**Theorem.** Let $n \ge 1$ and $X \subseteq \mathbb R^n$, with $\mathbb R^n$ ordered coordinatewise. For $1 \le j \le n$ let $L_j$ be the set of points of $\mathbb R^n$ with nonnegative coordinates and $j$-th coordinate $0$, and let $X - L_j = \{x - z : x \in X,\ z \in L_j\}$. Then the [inf-closure](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/sets-closed-under-joins-and-meets/inf-closure-of-a-subset.md) $F_{\min}(X)$ of $X$, the set of the coordinatewise minima of its finite nonempty subsets, satisfies

$$
F_{\min}(X) = \bigcap_{j=1}^{n} (X - L_j).
$$

## Depends on

- [Inf-closure of a subset](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/sets-closed-under-joins-and-meets/inf-closure-of-a-subset.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: the orthant lemma, the face lemma and the characterization, Lemmas 5–7 with their proofs (§4.2, pp. 10–11). <https://arxiv.org/abs/1006.1492v1>
