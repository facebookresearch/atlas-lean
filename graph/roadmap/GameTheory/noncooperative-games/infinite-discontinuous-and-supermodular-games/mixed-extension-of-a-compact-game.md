# Mixed extension of a compact game

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finite player set $N=\lbrace 1,\dots,n\rbrace$ in which every strategy set $S_i$ is a nonempty compact Hausdorff space and every payoff $u_i\colon S\to\mathbb{R}$ on $S=\prod_{i\in N}S_i$ is bounded and Borel measurable. Let $\Delta(S_i)$ be the set of regular Borel probability measures on $S_i$, with the weak-$\ast$ topology. For $\sigma_i\in\Delta(S_i)$, $i\in N$, write $\sigma_1\otimes\cdots\otimes\sigma_n$ for the unique regular Borel probability measure on $S$ that assigns $\sigma_1(B_1)\cdots\sigma_n(B_n)$ to every product $B_1\times\cdots\times B_n$ of Borel sets $B_i\subseteq S_i$. The mixed extension of $G$ is the game with strategy sets $\Delta(S_i)$ and payoffs

$$
U_i(\sigma_1,\dots,\sigma_n)=\int_S u_i\mathrm{d}(\sigma_1\otimes\cdots\otimes\sigma_n).
$$

A profile $\sigma^{\ast}=(\sigma^{\ast}_1,\dots,\sigma^{\ast}_n)$ is a mixed strategy Nash equilibrium of $G$ if $U_i(\sigma^{\ast})\ge U_i(\sigma_i,\sigma^{\ast}_{-i})$ for every player $i\in N$ and every $\sigma_i\in\Delta(S_i)$, where $(\sigma_i,\sigma^{\ast}_{-i})$ is the profile $\sigma^{\ast}$ with its $i$-th entry replaced by $\sigma_i$.

## Depends on

- [Strategic Game](../../not-yet-classified/part-02/strategic-game/strategic-game.md)

## Sources

- I. L. Glicksberg, "A Further Generalization of the Kakutani Fixed Point Theorem, with Application to Nash Equilibrium Points", *Proceedings of the American Mathematical Society* 3(1):170–174, 1952, [doi:10.1090/s0002-9939-1952-0046638-5](https://doi.org/10.1090/s0002-9939-1952-0046638-5), Section 2, pp. 172–173 (mixed strategies as regular probability measures and their equilibrium points).
