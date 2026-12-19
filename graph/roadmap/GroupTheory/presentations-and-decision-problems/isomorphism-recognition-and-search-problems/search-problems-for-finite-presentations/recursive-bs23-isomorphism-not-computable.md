# Isomorphisms to recursive presentations of BS(2,3) cannot be computed uniformly

**Lemma (Chiodo, Lemma 4.2).** Fix the finite presentation $P=\langle s,t\mid s^{-1}t^2s=t^3\rangle$ of the Baumslag–Solitar group $\mathrm{BS}(2,3)$. There is no partial algorithm that, given a recursive presentation $Q=\langle Y\mid S\rangle$ promised to define a group isomorphic to the group of $P$, always outputs words on $Y$ and its inverses for $s$ and $t$ that extend to an isomorphism from the group of $P$ onto the group of $Q$. Here $Y$ is finite and $S$ is given by a relator enumeration.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

- [Word-problem solvers for recursive presentations of BS(2,3) cannot be computed uniformly](recursive-bs23-word-problem-solver-not-computable.md)

## Expansion

Suppose such an algorithm returns the generator images for an isomorphism $\phi$. For each $y\in Y$, search in parallel over words $v$ on $s,t$ and their inverses for one whose substituted image $\phi(v)$ equals $y$ in the group of $Q$. Each equality can be recognized when $\phi(v)y^{-1}$ appears in the enumeration of words representing the identity in $Q$ (Lemma 2.4). Surjectivity guarantees a match for every $y$. The resulting words give the inverse on generators (Lemma 4.5). Substituting those words into any input word for $Q$ and using the fixed word-problem solver for $P$ would decide the word problem for $Q$. Theorem 4.1 excludes this uniform construction.

## Sources

- M. Chiodo, "The subgroup identification problem for finitely presented groups", International Journal of Algebra and Computation 23 (2013), no. 3, 673–684, https://doi.org/10.1142/S021819671350015X; arXiv:1109.1792v4, Definition 2.2 (p. 4), Lemma 2.4 (p. 5), Theorem 4.1 (p. 8), Lemma 4.2 (p. 9), and Lemma 4.5 (pp. 9–10).
