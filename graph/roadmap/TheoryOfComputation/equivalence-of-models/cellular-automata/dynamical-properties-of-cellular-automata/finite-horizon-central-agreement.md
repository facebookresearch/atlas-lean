# Finite-horizon central agreement is decidable

Given the finite alphabet, neighborhood and local rule table of a one-dimensional cellular automaton $F$ of radius $r$, a centered word $u$ in that alphabet, and a time bound $t\in\mathbb N$, consider the predicate $R_F(u,t)$: for all $0\le s\le t$ and all configurations $x,y$ having $u$ at the center, the two configurations $F^s(x)$ and $F^s(y)$ agree at each position in $[-r,r]$. This predicate is decidable uniformly in the given finite data. The check only uses finitely many initial cells: the region that can affect the central interval by time $t$, and the prescribed word. The finite restrictions of $x$ and $y$ on that region can be enumerated and the indicated iterates evaluated there.

## Depends on

- [Centered blocking words for one-dimensional cellular automata](centered-blocking-word.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), Proposition 11, p. 709, the predicate $R(u,t)$ and the finite check in its proof; also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2), §6.
