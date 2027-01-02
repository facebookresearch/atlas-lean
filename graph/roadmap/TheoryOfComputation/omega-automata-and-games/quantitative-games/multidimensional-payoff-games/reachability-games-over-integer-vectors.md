# Reachability games over integer vectors

A *reachability game over $\mathbb Z^k$* consists of a finite game graph whose vertices are split between player 1 and player 2, a weight function $w$ assigning a vector in $\mathbb Z^k$ to each edge, and an initial vector $\vec\nu\in\mathbb Z^k$. For a finite path $\pi'$, write $w(\pi')$ for the sum of its edge weights. An infinite play $\pi$ is won by player 1 when some finite prefix $\pi'$ of $\pi$ ends at a vertex of player 1 and satisfies $w(\pi')+\vec\nu=\vec 0$; otherwise player 2 wins. Given such a game and an initial vertex $v_0$, player 1 *wins the game from $v_0$* when he has a strategy under which every play from $v_0$, against every strategy of player 2, is won by player 1.

## Depends on

- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)

## Proof depends on

None.

## Sources

- Krishnendu Chatterjee and Yaron Velner, *Hyperplane separation technique for multidimensional mean-payoff games*, *Journal of Computer and System Sciences* 88, 2017, pp. 236–259, doi:[10.1016/j.jcss.2017.04.005](https://doi.org/10.1016/j.jcss.2017.04.005); read in arXiv:1210.3141v2 ([arXiv](https://arxiv.org/abs/1210.3141v2)), whose numbering and pages are used: Section 4.1, the definition of reachability games over $\mathbb Z^k$ and the decision problem of Lemma 16, p. 20.
