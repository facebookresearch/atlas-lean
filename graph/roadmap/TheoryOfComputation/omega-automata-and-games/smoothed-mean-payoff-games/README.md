# Worst-case and smoothed complexity of mean-payoff games

Mean-payoff games model repeated choices by a controller and its environment, for example in reactive synthesis and verification, and arise in dynamic optimization. The worst-case question and the smoothed results concern different inputs. The former asks for the winner on the **given** integer-weighted graph, in time polynomial in its bit length. In smoothed analysis the graph is fixed and the algorithm solves the game with the **sampled** rewards.

- [The worst-case polynomial-time winning-region question](worst-case-winning-region.md)
- [Ergodic mean-payoff game graphs](ergodic-game-graphs.md)
- [Independent edge rewards in the ergodic smoothed model](independent-edge-rewards.md)
- [Smoothed policy iteration on ergodic mean-payoff game graphs](ergodic-smoothed-policy-iteration.md)
- [Conditioning and discount selection in the ergodic proof](ergodic-proof-ingredients.md)
- [Verifying the restarting analysis on general game graphs](general-graph-restarting-analysis.md)

## Beyond ergodic graphs

Asadi, Chatterjee and Luo study a different perturbation model on general finite deterministic game graphs. The adversary fixes the graph and base rewards $r^0_e\in[-1,1]$. Each realized edge reward is $r_e=r^0_e+\xi_e$, where the noises are mutually independent, have Lebesgue densities bounded by $\phi>0$, and satisfy $\Pr(|\xi_e|>t)\le e^{-\theta t}$ for every $t>0$, with $\theta>0$.

Their Algorithm 3, for $n\ge2$ vertices, tries discount factors $1-e^{-k}$ for $k=0,\ldots,\lceil n\ln n\rceil$. At each discount it solves the discounted game and tests the resulting policies for mean-payoff optimality. It returns the first pair that passes and its value vector; if none passes, it invokes a mean-payoff strategy-improvement algorithm. The rewards are sampled once, not again at each restart.

The preprint's abstract describes the known deterministic algorithms as exponential in the worst case. For the perturbed problem, the authors write that their algorithm “achieves smoothed polynomial time for mean-payoff games, with both high-probability and expected runtime guarantees” (§8, Corollary 17). The preprint measures arithmetic operations: its high-probability polynomial depends on $n$, the number $m$ of edges, $\phi$, $1/\theta$ and the inverse failure probability; the expectation bound does not have the last parameter. The proof of Corollary 17 cites Lemmas 19 and 20, respectively. This is a claim of the cited preprint, not a worst-case bound for unperturbed binary weights.

## Sources

- Bruno Loff and Mateusz Skomra, [*Smoothed Analysis of Deterministic Discounted and Mean-Payoff Games*](https://doi.org/10.4230/LIPIcs.ICALP.2024.147), ICALP 2024, §§1.4–1.5 and 2, Theorems 2 and 10.
- Ali Asadi, Krishnendu Chatterjee and Ruichen Luo, [*Algorithms with Smoothed Polynomial-Time Complexity for Deterministic Discounted-sum and Mean-payoff Games*](https://arxiv.org/abs/2610.14150v1), arXiv:2610.14150v1 (9 October 2026), abstract and §1 (motivation and worst-case question), §3 (Definition 2 and complexity measures), §8 (Algorithm 3 and Corollary 17).
