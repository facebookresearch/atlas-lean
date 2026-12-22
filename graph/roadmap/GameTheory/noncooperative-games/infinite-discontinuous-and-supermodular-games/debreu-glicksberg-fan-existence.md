# Debreu–Glicksberg–Fan continuous game equilibrium existence theorem

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finite player set $N$, and write a profile $s\in S=\prod_{i\in N}S_i$ as $s=(s_i,s_{-i})$ with $s_{-i}\in S_{-i}=\prod_{j\ne i}S_j$.

1. **Pure strategy equilibrium.** Suppose every $S_i$ is a nonempty compact convex subset of a Hausdorff locally convex real topological vector space, every $u_i$ is continuous on $S$, and every $u_i$ is quasiconcave in $s_i$: for every $s_{-i}\in S_{-i}$ and every $\alpha\in\mathbb{R}$ the set $\lbrace s_i\in S_i : u_i(s_i,s_{-i})\ge\alpha\rbrace$ is convex. Then $G$ has a [pure-strategy Nash equilibrium](../../not-yet-classified/part-02/strategic-game/is-nash.md) $s^{\ast}$. In particular this holds when every $S_i$ is a nonempty compact convex subset of a Euclidean space.
2. **Mixed strategy equilibrium.** Suppose every $S_i$ is a nonempty compact Hausdorff space and every $u_i$ is continuous on $S$. Then $G$ has a mixed strategy Nash equilibrium.

## Depends on

- [Strategic Game](../../not-yet-classified/part-02/strategic-game/strategic-game.md)
- [Pure-strategy Nash equilibrium](../../not-yet-classified/part-02/strategic-game/is-nash.md)
- [Mixed extension of a compact game](mixed-extension-of-a-compact-game.md)

## Proof depends on

- [Fan–Glicksberg fixed-point theorem](../../../Analysis/fixed-point-theory/fan-glicksberg-fixed-point-theorem.md)

## Expansion

- Berge's maximum theorem: for continuous $u_i$ on compact $S$ the best-reply correspondence $B_i(s_{-i})=\operatorname{argmax}_{s_i\in S_i}u_i(s_i,s_{-i})$ has nonempty values and closed graph, and quasiconcavity in $s_i$ makes its values convex; apply the fixed-point theorem to $s\mapsto\prod_i B_i(s_{-i})$.
- For the mixed statement, show that $\Delta(S_i)$ is a compact convex subset of the dual of $C(S_i)$ with the weak-$\ast$ topology, and that $U_i$ is jointly continuous and affine in each $\sigma_i$; then apply the pure statement to the mixed extension.

## Sources

- Gerard Debreu, "A Social Equilibrium Existence Theorem", *Proceedings of the National Academy of Sciences* 38(10):886–893, 1952, [doi:10.1073/pnas.38.10.886](https://doi.org/10.1073/pnas.38.10.886), Section 2, Theorem, p. 888 (equilibrium of a social system on contractible polyhedra in Euclidean space, which contains the existence of equilibrium points of $N$-person games).
- Ky Fan, "Fixed-point and minimax theorems in locally convex topological linear spaces", *Proceedings of the National Academy of Sciences* 38(2):121–126, 1952, [doi:10.1073/pnas.38.2.121](https://doi.org/10.1073/pnas.38.2.121), Theorem 2, p. 125 (an intersection theorem for products of compact convex sets in locally convex spaces; item 1 is its application to the graphs of the best-reply correspondences).
- I. L. Glicksberg, "A Further Generalization of the Kakutani Fixed Point Theorem, with Application to Nash Equilibrium Points", *Proceedings of the American Mathematical Society* 3(1):170–174, 1952, [doi:10.1090/s0002-9939-1952-0046638-5](https://doi.org/10.1090/s0002-9939-1952-0046638-5), Section 2, pp. 172–173 (item 2).
