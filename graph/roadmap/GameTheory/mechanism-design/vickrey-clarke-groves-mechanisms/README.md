# Vickrey–Clarke–Groves mechanisms

Agents with quasi-linear utilities report valuations over a set of alternatives. A VCG mechanism chooses an alternative that maximizes the reported social welfare and charges each agent a term independent of its own report minus the reported welfare of the others; each agent's utility is then the social welfare minus a term it cannot influence, so truthful reporting is a dominant strategy (Nisan 2007, Theorem 9.17, crediting Vickrey 1961, Clarke 1971 and Groves 1973). With the Clarke pivot term, the best welfare the others could get without the agent, no agent is ever paid and, for nonnegative valuations, every truthful agent gets a nonnegative utility (Nisan 2007, Lemma 9.20). Vickrey's second-price auction, in which the highest bidder wins and pays the highest competing bid, is the VCG mechanism with Clarke pivot payments for one item, with the possible winners as alternatives (Nisan 2007, §9.3.5.1); it is therefore truthful (Nisan 2007, Proposition 9.13).

- [Social welfare](welfare.md)
- [Welfare of the others](others-welfare.md)
- [Welfare decomposition](welfare-eq.md)
- [The others' welfare ignores the own valuation](others-welfare-update.md)
- [Incentive compatibility (quasi-linear, dominant strategies)](is-incentive-compatible.md)
- [Groves payment](groves-payment.md)
- [Pivot terms independent of the own report](independent-of-own.md)
- [VCG truthfulness, pointwise](groves-payment-truthful.md)
- [Vickrey–Clarke–Groves theorem](is-incentive-compatible-groves.md)
- [Clarke pivot term](clarke-pivot.md)
- [The Clarke pivot term ignores the own report](clarke-pivot-independent.md)
- [VCG with Clarke pivot payments is incentive compatible](is-incentive-compatible-clarke.md)
- [No positive transfers](clarke-payment-nonneg.md)
- [Individual rationality](clarke-utility-nonneg.md)

## Vickrey's second-price auction

- [Single-item valuations](single-item.md)
- [Welfare of a winner](welfare-single-item.md)
- [Others' welfare of a winner](others-welfare-single-item.md)
- [Changing one bid changes one valuation](update-single-item.md)
- [Some other agent exists](nonempty-others.md)
- [Second-price payment](second-price-payment.md)
- [The second-price auction is the VCG mechanism with Clarke pivot payments](groves-payment-single-item.md)
- [Vickrey's theorem](second-price-truthful.md)

## Vickrey–Clarke–Groves mechanisms

- [Efficiency and truthfulness do not imply budget balance](vcg-is-not-budget-balanced.md)

## Second-price auction with least-index tie-break

- [Winner of a second-price auction with least-index tie-break](vickrey-winner.md)
- [Price in a second-price auction](vickrey-price.md)
- [Utility in a second-price auction](vickrey-utility.md)
- [Vickrey Winner max](vickrey-winner-max.md)
- [Truthful bidding is weakly dominant in a second-price auction](vickrey-truthful-dominant.md)
- [Truthful bidding in a second-price auction is individually rational](vickrey-ir.md)

## Two bidders, two types: the second-price auction versus a reserve price

- [A buyer's type](value.md)
- [The value of a type](to-real.md)
- [Values are nonnegative](to-real-nonneg.md)
- [The type set is `{low, high}`](univ-eq.md)
- [Sum over the two types](sum-univ.md)
- [The other buyer](other.md)
- [A two-buyer profile is the pair of its entries](profile-eq.md)
- [Prior on a type](type-prob.md)
- [Independent prior](prior.md)
- [Every profile has probability `1 / 4`](prior-eq.md)
- [Expectation over type profiles](expect.md)
- [Expectation as an average of the four profiles](expect-eq.md)
- [The prior is normalized](expect-one.md)
- [Single-item valuation of a type](sale-value.md)
- [Ordinary second-price winner](second-price-winner.md)
- [Ordinary second-price payment](second-price-payment-2.md)
- [The ordinary second-price auction](second-price.md)
- [Welfare of a winner](welfare-sale-value.md)
- [Others' welfare of a winner](others-welfare-sale-value.md)
- [The ordinary second-price auction is VCG with Clarke pivot payments](second-price-eq-vcg.md)
- [The ordinary second-price auction is DSIC on the type domain](second-price-is-dominant-strategy-incent.md)
- [The ordinary second-price auction is ex-post IR on the type domain](second-price-is-ex-post-individually-rat.md)
- [Valuation of a type over sale outcomes](reserve-value.md)
- [Reserve winner](reserve-winner.md)
- [Reserve payment](reserve-payment.md)
- [The reserve auction](reserve.md)
- [The reserve auction is DSIC on the type domain](reserve-is-dominant-strategy-incentive-c.md)
- [The reserve auction is ex-post IR on the type domain](reserve-is-ex-post-individually-rational.md)
- [Realized welfare of the ordinary auction](second-price-welfare.md)
- [Realized revenue of the ordinary auction](second-price-revenue.md)
- [Realized welfare of the reserve auction](reserve-welfare.md)
- [Realized revenue of the reserve auction](reserve-revenue.md)
- [Payoffs in the ordinary auction](payoff-second-price.md)
- [The reserve price `3` leaves the buyers nothing](payoff-reserve-three.md)
- [Expected buyer surplus of the ordinary auction is `1`](expected-surplus-second-price.md)
- [Expected revenue of the ordinary auction is `3 / 2`](expected-revenue-second-price.md)
- [Expected revenue of the reserve price `3` is `9 / 4`](expected-revenue-reserve-three.md)
- [Expected welfare of the ordinary auction is `5 / 2`](expected-welfare-second-price.md)
- [Expected welfare of the reserve price `3` is `9 / 4`](expected-welfare-reserve-three.md)
- [The reserve price raises strictly more revenue](revenue-second-price-lt-reserve.md)
- [The ordinary auction is strictly more efficient](welfare-reserve-lt-second-price.md)

## VCG mechanisms on a private-type domain

- [Ex-post individual rationality](is-ex-post-individually-rational.md)
- [Valuations of a type profile](of-types.md)
- [The direct mechanism on types](direct.md)
- [One report changes one valuation](of-types-update.md)
- [Comparison with the direct-mechanism predicate](is-incentive-compatible-iff.md)
- [Restriction to a type domain](is-dominant-strategy-incentive-compatibl.md)
- [The VCG theorem on a type domain](is-dominant-strategy-incentive-compatibl-2.md)
- [Ex-post individual rationality of VCG with Clarke pivot payments](is-ex-post-individually-rational-clarke.md)

## Participation and payment shifts in a Groves mechanism

- [Groves utility nonneg iff](groves-utility-nonneg-iff.md)
- [Is Incentive Compatible add iff](is-incentive-compatible-add-iff.md)
- [Dobzinski–Nisan–Schapira: universally truthful mechanisms that succeed with high probability](dobzinski-nisan-schapira-truthful-subadditive.md)
- [Dobzinski: breaking the logarithmic barrier for truthful combinatorial auctions](dobzinski-breaking-the-logarithmic-barrier.md)
- [Assadi–Singla: universally truthful O((log log m)^3)-approximation for XOS bidders](assadi-singla-improved-truthful-xos-auctions.md)
- [Mirrokni–Schapira–Vondrák: tight value-query lower bounds for welfare maximization](value-query-lower-bounds-for-welfare.md)
- [Feige: rounding the welfare LP for subadditive and fractionally subadditive utilities](feige-subadditive-welfare-approximation.md)
- [Vondrák: continuous greedy gives the optimal 1 − 1/e for submodular welfare with value queries](vondrak-continuous-greedy-submodular-welfare.md)
- [Khot–Lipton–Markakis–Mehta: NP-hardness of approximating submodular welfare beyond 1 − 1/e](khot-lipton-markakis-mehta-welfare-hardness.md)
- [Lehmann–Lehmann–Nisan: greedy allocation for submodular bidders](lehmann-lehmann-nisan-greedy-submodular-welfare.md)
- [Nisan–Segal: efficient allocation requires revealing supporting prices](nisan-segal-communication-of-efficiency.md)
- [Saks–Yu: weak monotonicity suffices for truthfulness on convex domains](saks-yu-weak-monotonicity-on-convex-domains.md)

## Related topics

- [Revelation principle](../revelation-principle/README.md): dominant-strategy incentive compatibility of direct mechanisms.
- [Myerson–Satterthwaite theorem](../myerson-satterthwaite.md): in bilateral trade no Bayesian incentive-compatible, individually rational mechanism is efficient without a subsidy, so efficiency, budget balance and participation cannot all be had.
- [Gibbard–Satterthwaite theorem](../../social-choice/gibbard-satterthwaite-theorem/README.md): the impossibility without money that quasi-linear transfers circumvent.
- [Selfish routing and the price of anarchy](../../noncooperative-games/selfish-routing-and-the-price-of-anarchy/README.md): the cost of equilibria of a given game, where mechanism design chooses the game.
