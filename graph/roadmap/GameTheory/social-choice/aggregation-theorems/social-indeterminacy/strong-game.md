# Strong game

Let $N$ be a set of voters. A cooperative game assigns a real worth $v(S)$ to each coalition $S \subseteq N$, with $v(\emptyset)=0$. The game is **strong** if

$$
v(S)+v(N\setminus S)=1 \qquad \text{for every } S\subseteq N.
$$

No game on the empty voter set is strong. For a [simple game](../../../cooperative-games/voting-games-and-pivotal-power/is-simple.md), all worths are $0$ or $1$ and $v(N)=1$. Strength then means that exactly one of each pair of complementary coalitions is [winning](../../../cooperative-games/voting-games-and-pivotal-power/is-winning.md), that is, has worth $1$.

## Sources

- Background for strong simple games: G. Kalai, [“Social Indeterminacy”](https://doi.org/10.1111/j.1468-0262.2004.00543.x), *Econometrica* 72(5) (2004), 1565–1581, Section 1 (simple games) (not read; unverified).
