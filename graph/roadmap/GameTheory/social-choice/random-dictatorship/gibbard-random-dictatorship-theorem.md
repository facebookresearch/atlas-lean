# Gibbard's random dictatorship theorem

Let $A$ be a finite set of alternatives with $\lvert A\rvert\ge 3$, let $N=\{1,\dots,n\}$ with $n\ge 1$, and let $d\colon\mathcal{L}(A)^N\to\Delta(A)$ be a decision scheme on profiles of linear orders. Then $d$ is strategy-proof in the stochastic dominance sense and ex post efficient if and only if it is a random dictatorship: there are weights $\lambda_1,\dots,\lambda_n\ge 0$ with $\sum_i\lambda_i=1$ such that, for every profile $P$ and every $a\in A$,

$$d(P)(a)=\sum_{i\in N:\ t(P_i)=a}\lambda_i,$$

where $t(P_i)$ denotes the top alternative of $P_i$.

## Remarks

The "only if" direction is Corollary 1 of Gibbard (1977, Section 5, pp. 677–678), credited there to Sonnenschein, which concludes that $d$ is a probability mixture of dictatorial decision schemes; grouping the mixture weights by dictator gives the weights $\lambda_i$. It follows from the weak version of the paper's main theorem (Section 4): every strategy-proof decision scheme is a probability mixture of decision schemes each of which is unilateral or duple.

The hypothesis $\lvert A\rvert\ge 3$ cannot be dropped. With $A=\{a,b\}$ and $n=3$, deterministic majority rule is strategy-proof and ex post efficient. It is not a random dictatorship: the profiles whose tops are $(a,a,b)$, $(a,b,a)$ and $(b,a,a)$ would force $\lambda_1+\lambda_2=\lambda_1+\lambda_3=\lambda_2+\lambda_3=1$, so $\lambda_1+\lambda_2+\lambda_3=\tfrac{3}{2}\ne 1$.

## Expansion

1. Check that every random dictatorship is strategy-proof and ex post efficient: each dictator component puts all mass on the reporter's top alternative, which is never unanimously dominated, and an agent's report affects only the mass $\lambda_i$, which truthful reporting places on that agent's best alternative.
2. Show that stochastic dominance strategy-proofness implies *localization* (a change in one agent's preference that only swaps two adjacent alternatives moves probability only between those two alternatives) and *monotonicity* (the alternative moved up does not lose probability).
3. Prove Gibbard's decomposition: with $\lvert A\rvert\ge 3$, every strategy-proof decision scheme is a probability mixture of strategy-proof schemes each of which is either unilateral (depends on a single agent's preference) or duple (has a two-element range).
4. Use ex post efficiency to eliminate duple components: with at least three alternatives, a profile where a third alternative unanimously dominates both members of a duple range forces positive probability on a dominated alternative unless that component has weight zero.
5. Use ex post efficiency to show that each remaining unilateral component places all probability on the top alternative of its agent, and aggregate the component weights by agent to obtain $\lambda$.

## Depends on

- [Random decision scheme and SD strategy-proofness](random-decision-scheme-and-sd-strategy-proofness.md)

## Sources

- Allan Gibbard, "Manipulation of Schemes that Mix Voting with Chance", *Econometrica* 45(3):665–681, 1977, [doi:10.2307/1911681](https://doi.org/10.2307/1911681), Section 5, Corollary 1 (pp. 677–678), and the theorem of Section 4.
