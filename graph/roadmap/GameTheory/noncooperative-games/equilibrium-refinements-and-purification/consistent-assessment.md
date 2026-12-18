# Consistent assessment

Let $\Gamma$ be a finite extensive-form game with information sets in which every player has perfect recall and every move of chance has positive probability. A system of beliefs $\mu$ assigns to every information set $h$ of every player a probability distribution $\mu(\cdot\mid h)$ on the nodes of $h$. An assessment is a pair $(b,\mu)$ of a behavior strategy profile $b$ and a system of beliefs $\mu$. A behavior strategy profile is completely mixed if it gives every choice at every information set positive probability; it then reaches every node $x$ with positive probability $P_b(x)$, and every information set $h$ with probability $P_b(h)=\sum_{x\in h}P_b(x)\gt 0$.

The assessment $(b,\mu)$ is consistent if there is a sequence $(b^k)_{k\ge 1}$ of completely mixed behavior strategy profiles with $b^k\to b$ such that, for every information set $h$ and every node $x\in h$,

$$
\mu(x\mid h)=\lim_{k\to\infty}\frac{P_{b^k}(x)}{P_{b^k}(h)} .
$$

## Depends on

- [Finite extensive-form game with information sets](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)

## Sources

- David M. Kreps and Robert Wilson, "Sequential Equilibria", *Econometrica* 50(4):863–894, 1982, [doi:10.2307/1912767](https://doi.org/10.2307/1912767), Section 5.
