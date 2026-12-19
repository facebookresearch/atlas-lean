# Weak games and consistent signature assignments

A *weak game* is a tuple $G = \langle P, P_1, P_2, \to, \rho \rangle$ where:

- $P$ is a set of positions (possibly infinite);
- $P_1$ and $P_2$ form a disjoint partition of $P$ into the positions of player $1$ and player $2$, respectively;
- $\to \subseteq P \times P$ is a successor relation such that every position $p \in P$ has only finitely many successors $p'$ with $p \to p'$;
- $\rho : P \to \mathbb N$ is a rank function that is non-increasing along transitions: $\rho(p) \ge \rho(p')$ whenever $p \to p'$.

**Plays and winning conditions.** A *play* $\pi$ of $G$ is a nonempty finite or infinite sequence $p_0 p_1 \dots$ of positions such that $p_i \to p_{i+1}$ for each applicable $i$. For an infinite play $\pi$, since $\rho(p_0) \ge \rho(p_1) \ge \dots$ in $\mathbb N$, there exists an index $i$ with $\rho(p_j) = \rho(p_i)$ for all $j > i$; its *limit rank* is defined to be $\rho(\pi) = \rho(p_i)$. A play $\pi$ is *complete* if either it is finite and its last position has no successor, or it is infinite. A complete play $\pi$ is *winning for player $1$* if either it is finite and ends at a position in $P_2$, or it is infinite and $\rho(\pi)$ is even. Symmetrically, $\pi$ is *winning for player $2$* if either it is finite and ends at a position in $P_1$, or it is infinite and $\rho(\pi)$ is odd.

**Strategies.** For $l \in \{1, 2\}$ and $p \in P$, a *strategy* for player $l$ from $p$ is a tree $\tau \subseteq P^{<\omega}$ of finite plays of $G$ (nonempty prefix-closed set of finite plays) such that:

1. the length-one play $p$ belongs to $\tau$ and is its root;
2. whenever a finite play $\pi \in \tau$ ends at a position $p' \in P_l$ that has at least one successor, $\pi$ has a unique child $\pi p'' \in \tau$ (with $p' \to p''$); if $p'$ has no successor, $\pi$ has no child in $\tau$;
3. whenever $\pi \in \tau$ ends at a position $p' \in P_{3-l}$, $\tau$ contains $\pi p''$ for every $p'' \in P$ with $p' \to p''$.

Call $\tau$ *positional* whenever the unique successor $p''$ selected in (2) is determined solely by the last position $p'$ of $\pi$. A play $\pi$ *conforms to* $\tau$ (a *play by $\tau$*) when all of its nonempty finite prefixes lie in $\tau$; equivalently, the finite plays by $\tau$ are the members of $\tau$, and the infinite plays by $\tau$ are the infinite branches through $\tau$. Player $l$ *wins with* $\tau$ (that is, $\tau$ is a *winning strategy* for player $l$) when player $l$ wins every complete play conforming to $\tau$.

**Consistent signature assignments.** Equip $\mathbb N \times \mathbb N$ with the strict lexicographic order $<$, setting $\langle n, m \rangle < \langle n', m' \rangle$ whenever $n < n'$, or both $n = n'$ and $m < m'$, and let $\le$ denote its reflexive closure. A *consistent signature assignment* for $G$ is a function $\alpha : W \to \mathbb N$ defined on a subset $W \subseteq P$ such that:

- for every $p \in W \cap P_1$, there exists $p' \in W$ with $p \to p'$ and $\langle \rho(p'), \alpha(p') \rangle \le \langle \rho(p), \alpha(p) \rangle$, with strict inequality whenever $\rho(p)$ is odd;
- for every $p \in W \cap P_2$ and every $p' \in P$ with $p \to p'$, we have $p' \in W$ and $\langle \rho(p'), \alpha(p') \rangle \le \langle \rho(p), \alpha(p) \rangle$, with strict inequality whenever $\rho(p)$ is odd.

Degenerate cases: $P = \emptyset$ is allowed, and the empty function ($W = \emptyset$) is vacuously a consistent signature assignment; a position $p \in P_1$ with no successor cannot belong to $W$, whereas a position $p \in P_2$ with no successor satisfies the second condition vacuously.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.4 (p. 6).
