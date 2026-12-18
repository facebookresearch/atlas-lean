# Random serial dictatorship equals core from random endowments

In house allocation, choosing a uniformly random order of agents and letting them pick in turn yields exactly the same lottery over assignments as endowing agents uniformly at random and taking the core of the resulting housing market.

**Setting.** Agents $N$ and houses $H$ with $|N|=|H|=n\ge 1$; each agent has a strict preference on $H$. For an ordering $\pi$ of $N$, the serial dictatorship $SD^{\pi}$ lets agents choose, in order $\pi$, their favorite remaining house. For an endowment (bijection) $e:N\to H$, the housing market has a unique core assignment $\mathrm{Core}(e)$, computed by top trading cycles. Random serial dictatorship draws $\pi$ uniformly among the $n!$ orderings; core from random endowments draws $e$ uniformly among the $n!$ bijections.

**Theorem (Abdulkadiroglu and Sonmez 1998).** For every preference profile and every assignment $\mu$,

$$
\#\{\pi:SD^{\pi}=\mu\}=\#\{e:\mathrm{Core}(e)=\mu\},
$$

so the two mechanisms induce the same probability distribution over assignments.

## Expansion

- Fix $\mu$ and build an explicit bijection between orderings $\pi$ with $SD^{\pi}=\mu$ and endowments $e$ with $\mathrm{Core}(e)=\mu$.
- Map $\pi$ to an endowment by following the cycle structure produced when top trading cycles is run in parallel with the dictatorship order.
- Check that top trading cycles at that endowment reproduces $SD^{\pi}$ and that the map is invertible; equal counts give equal lotteries.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Abdulkadiroglu, T. Sonmez, Random Serial Dictatorship and the Core from Random Endowments in House Allocation Problems, Econometrica 66 (1998), 689–701: [doi:10.2307/2998580](https://doi.org/10.2307/2998580).
