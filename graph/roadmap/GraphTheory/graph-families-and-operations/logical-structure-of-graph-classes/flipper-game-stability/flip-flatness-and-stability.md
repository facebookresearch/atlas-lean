# Flip-flatness characterizes monadic stability

A class $\mathcal C$ of graphs is monadically stable if and only if it is flip-flat. Flip-flatness asks for the scattering property at every radius, with a flip bound for that radius that is uniform over graphs and target set sizes (Definition 7).

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)
- [Flip-flat graph classes](flip-flatness.md)

## Proof depends on

- [Atomic flips](atomic-flips.md)
- [Flip-flat graph classes](flip-flatness.md)

## Expansion

Separate the implications of the flip-flatness theorem of Dreier, Mählmann, Siebertz and Toruńczyk. For the forward implication, the alternative proof in §3 passes from separation to bounded wins in the confining game, then gives Localizer a counterstrategy if flip-flatness fails. For the reverse implication, supply the independent flip-flatness-to-stability result used to close the chain in Figure 2.

- Define, for a graph $G$ and a finite set $S\subseteq V(G)$, the $S$-classes of $G$ as the singletons $\{s\}$ with $s\in S$ and the nonempty sets $\{v\in V(G)\setminus S: N(v)\cap S=T\}$ with $T\subseteq S$, and an $S$-flip of $G$ as a graph $G\oplus\mathcal F$ obtained by applying a set $\mathcal F$ of [atomic flips](atomic-flips.md) $(X,Y)$ whose sets $X$ and $Y$ are $S$-classes (Gajarský et al., 2023, §2, “Flips”, and §3.1).
- Define, for $r\in\mathbb N$, a graph $G$, a finite set $S\subseteq V(G)$ and sets $A,B\subseteq V(G)$, that $A$ and $B$ are $r$-separated over $S$ if some $S$-flip of $G$ has no path of length at most $r$ from a vertex of $A$ to a vertex of $B$, and that two vertices $a,b$ are $r$-separated over $S$ if some $S$-flip $H$ of $G$ has $\operatorname{dist}_H(a,b)>r$ (Gajarský et al., 2023, §3.1, Definition 9).
- Define a graph $M$ to be $r$-separable if for every elementary extension $N$ of $M$ and every vertex $v$ of $N$ outside $M$ there is a finite set $S\subseteq V(M)$ such that $\{v\}$ and $V(M)$ are $r$-separated over $S$ in $N$ (Gajarský et al., 2023, §3.2, Definition 11).
- Use the [confining Flipper game with qf-definable separation](confining-game-with-definable-separation.md) of radius $r$ on a nonempty graph $G$: starting from $A_0=V(G)$ and $S_0=\emptyset$, in round $k\ge1$ Flipper wins if $|A_{k-1}|=1$; otherwise Localizer picks $c_k\in A_{k-1}$, the arena becomes the set $A_k$ of vertices $w\in A_{k-1}$ such that $w$ and $c_k$ are not $r$-separated over $S_{k-1}$ in $G$, and Flipper picks $s_k\in V(G)$ and sets $S_k=S_{k-1}\cup\{s_k\}$ (Gajarský et al., 2023, §3.1).
- Prove that every monadically stable graph is $r$-separable for every $r\in\mathbb N$ (stated without proof in Gajarský et al., 2023, §3.2, Theorem 12).
- Prove that if a class $\mathcal C$ of graphs is monadically stable, then every model of the first-order theory of $\mathcal C$ is a monadically stable graph (used without proof in Gajarský et al., 2023, §3.2, footnote 5, citing Braunfeld and Laskowski, “Existential characterizations of monadic NIP”, 2022).
- Use [the bound on confining wins from separability](confining-wins-from-separability.md): if every model of the first-order theory of a class $\mathcal C$ of graphs is $r$-separable, then there is $k\in\mathbb N$ such that Flipper wins the confining Flipper game with qf-definable separation of radius $r$ on every nonempty $G\in\mathcal C$ within $k$ rounds (stated without proof in Gajarský et al., 2023, §3.3, Theorem 16).
- Apply [flip-flatness from bounded confining wins](flip-flatness-from-confining-wins.md): if for every $r\in\mathbb N$ there is $k\in\mathbb N$ such that Flipper wins the confining Flipper game with qf-definable separation of radius $r$ on every nonempty graph of a class $\mathcal C$ within $k$ rounds, then $\mathcal C$ is [flip-flat](flip-flatness.md) (stated without proof in Gajarský et al., 2023, §3, Figure 2 and the discussion of (5) to (7)).

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §2, Theorem 8 (attributed to Dreier, Mählmann, Siebertz and Toruńczyk), and §3, Figure 2 and the discussion of (5) to (7) to (1), p. 128:9.
