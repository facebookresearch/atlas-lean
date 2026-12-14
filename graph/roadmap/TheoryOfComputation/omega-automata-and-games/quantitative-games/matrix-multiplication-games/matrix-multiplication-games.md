# Matrix multiplication games

In a matrix multiplication game two players alternately write matrices from two fixed sets, Adam first, and Adam pays Eve the exponential growth rate of the norm of the resulting infinite product.

**Definition.** Let $M$ and $N$ be finite index sets, $\mathcal{A}$ a nonempty set of $M \times N$ real matrices and $\mathcal{E}$ a nonempty set of $N \times M$ real matrices (the [arena](../arena.md)). In the *matrix multiplication game* (MMG) on $(\mathcal{A}, \mathcal{E})$, at each [round](../round.md) $i = 1, 2, \dots$ Adam writes $A_i \in \mathcal{A}$ and then Eve writes $E_i \in \mathcal{E}$; a [*play*](../play.md) is the infinite sequence $A_1 E_1 A_2 E_2 \cdots$. A [strategy of Adam](../adam-strategy.md) is a map $\sigma : (\mathcal{A} \mathcal{E})^* \to \mathcal{A}$ and a [strategy of Eve](../eve-strategy.md) is a map $\tau : (\mathcal{A} \mathcal{E})^* \mathcal{A} \to \mathcal{E}$; a pair $(\sigma, \tau)$ determines a unique play, and Adam pays Eve

$$
P(\sigma, \tau) = \limsup_{k \to \infty} \Big\lVert \prod_{i=1}^{k} A_i E_i \Big\rVert^{1/k} \in [0, \infty],
$$

where the product is taken from left to right and $\lVert B \rVert = \sum_{i, j} |B_{ij}|$ is the entrywise $1$-norm; the payoff can be $+\infty$ when the sets are unbounded. A player *ensures* a bound $V \in [0, \infty]$ if some strategy of theirs guarantees it against every strategy of the opponent: [Adam](../adam-ensures.md) has a strategy $\sigma_0$ with $P(\sigma_0, \tau) \le V$ for every $\tau$, and [Eve](../eve-ensures.md) has a strategy $\tau_0$ with $P(\sigma, \tau_0) \ge V$ for every $\sigma$. The game is [*determined with value $V$*](../determined-with-value.md) if both hold.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", *33rd Symposium on Theoretical Aspects of Computer Science (STACS 2016)*, Leibniz International Proceedings in Informatics 47, 2016, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11); numbering of arXiv:1506.04885v3: the definition of matrix multiplication games and their payoff in Section 3 (the two games) and the notion of determinacy with a value in the proofs of Lemmas 3 and 4.
