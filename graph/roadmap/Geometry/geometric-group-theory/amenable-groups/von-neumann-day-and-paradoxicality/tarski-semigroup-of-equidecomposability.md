# Tarski type semigroup of a group action

For a group $G$ acting on a set $X$, the Tarski type semigroup $S(G, X)$ is the commutative monoid of equidecomposability classes of bounded subsets of $X \times \mathbb{N}$ under $G$-translations and index shifts, with addition given by disjoint union.

**Definition (Tarski, 1938).** Let a group $G$ act on a set $X$. Consider the collection $\mathcal{B}(X)$ of all subsets $A \subseteq X \times \mathbb{N}$ that are bounded in the second coordinate (contained in $X \times \{0, 1, \dots, k\}$ for some $k \in \mathbb{N}$). Two sets $A, B \in \mathcal{B}(X)$ are **$(G \times \mathbb{N})$-equidecomposable**, written $A \sim B$, if there exist finite partitions $A = \bigsqcup_{i=1}^m A_i$ and $B = \bigsqcup_{i=1}^m B_i$, elements $g_1, \dots, g_m \in G$, and integers $n_1, \dots, n_m \in \mathbb{Z}$ such that $B_i = \{(g_i x, k + n_i) \mid (x, k) \in A_i\}$ for each $i$.

The **Tarski type semigroup** $S(G, X) = \mathcal{B}(X) / {\sim}$ is the set of equidecomposability classes $[A]$, equipped with the commutative associative binary operation

$$
[A] + [B] = \bigl[A \cup \{(x, k + r) \mid (x, k) \in B\}\bigr]
$$

where $r \in \mathbb{N}$ is chosen large enough that the two sets are disjoint, with identity element $0 = [\emptyset]$, distinguished unit $e = [X \times \{0\}]$, and algebraic preorder $\alpha \le \beta \iff \exists \gamma \in S(G, X)$ with $\alpha + \gamma = \beta$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

None.

## Sources

- Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938), 207–223, [DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223).
- Stan Wagon, *The Banach–Tarski Paradox*, Cambridge University Press (1993), [DOI 10.1017/CBO9780511609596](https://doi.org/10.1017/CBO9780511609596), Chapter 8 and Chapter 9, Section 9.1.
