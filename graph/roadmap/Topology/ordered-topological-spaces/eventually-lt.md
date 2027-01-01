# Strictly ordered limits give an eventual strict inequality

Let $Y$ be a set with a topology and a linear order. Suppose the set

$$
\{(u,v)\in Y\times Y:u\le v\}
$$

is closed in the product topology. Let $I$ be a set, $\mathcal F$ a filter on $I$, and $f,g:I\to Y$ two functions. Suppose that $f$ tends to $y\in Y$ and $g$ tends to $z\in Y$ along $\mathcal F$: the preimage of each neighborhood of the respective limit belongs to $\mathcal F$.

If $y<z$, then

$$
\{i\in I:f(i)<g(i)\}\in\mathcal F.
$$

The filter need not be proper: the family of all subsets of $I$ is allowed.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Filter.Tendsto.eventually_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/OrderClosed.lean#L694-L699), with the [order and topology assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/OrderClosed.lean#L648-L650) and the [closed order relation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/OrderClosed.lean#L84-L90).
