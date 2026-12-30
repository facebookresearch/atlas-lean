# Free riding in total-effort reliability games

Let $I$ be a finite nonempty set of agents with decidable equality. Each agent $i$ chooses a real effort $x_i \ge 0$, has benefit $v_i > 0$ and pays $c_i > 0$ per unit of effort. Write $S(x)=\sum_{i\in I} x_i$. The reliability function $P:\mathbb R\to[0,1]$ is nondecreasing, strictly concave on $[0,\infty)$ and differentiable there, with a right derivative at zero. Agent $i$ minimises the expected cost

$$
C_i(x)=v_i(1-P(S(x)))+c_i x_i.
$$

Let $x$ be a pure Nash equilibrium, so no agent can lower its own cost by changing its effort alone. Let $y$ minimise $\sum_{i\in I} C_i(y)$ over all nonnegative effort profiles. Then

$$
S(x)\le S(y),\qquad
\text{and if } |I|\ge 2 \text{ and } S(y)>0,\quad S(x)<S(y).
$$

## Sources

- Hal R. Varian, "System Reliability and Free Riding", Economics of Information Security, Springer, 2004; author's copy of November 30, 2004: §4.1 (Fact 3). For two agents, Varian reports that equilibrium effort falls short of the social optimum. The extension to other numbers of agents is derived here and proved in the linked declaration.
