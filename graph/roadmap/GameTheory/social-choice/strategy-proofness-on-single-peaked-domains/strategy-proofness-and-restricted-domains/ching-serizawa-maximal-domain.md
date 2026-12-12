# Ching-Serizawa maximal domain for division

When the amount of a good to be divided can vary, single-plateaued preferences form the largest domain containing the single-peaked preferences on which some rule is strategy-proof, efficient and symmetric. For one fixed amount the single-plateaued domain admits such a rule too, but so do some domains that contain the single-peaked preferences and are not contained in the single-plateaued domain.

**Setting.** Let $N=\{1,\dots,n\}$ with $n\ge 2$ and $M>0$. A continuous weak order $R$ on $[0,M]$ is *single-plateaued* if there are $0\le\underline p\le\overline p\le M$ such that $R$ is strictly increasing on $[0,\underline p]$, indifferent on $[\underline p,\overline p]$ and strictly decreasing on $[\overline p,M]$; it is single-peaked when $\underline p=\overline p$. Let $\mathcal S$ and $\mathcal{SP}$ be the sets of continuous single-peaked and single-plateaued preferences. For a domain $\mathcal D$, rules, strategy-proofness, efficiency and symmetry are as in [Uniform rule for the division problem](uniform-rule-division-problem.md) and the uniform-rule characterization.

**Fixed amount.** $\mathcal{SP}$ admits a rule that is strategy-proof, efficient and symmetric. A domain $\mathcal D$ with

$$
\mathcal S\subseteq\mathcal D
$$

that admits such a rule need not be contained in $\mathcal{SP}$. Let $R^*$ be represented on $[0,M]$ by the continuous function with slope $0$ on $[\tfrac{M}{4n},\tfrac{M}{2n}]$ and slope $1$ elsewhere. It is strictly increasing except for a flat interval below its unique top $M$, so it is not single-plateaued. On $\mathcal D=\mathcal S\cup\{R^*\}$ apply the uniform rule and treat $R^*$ as a strictly increasing preference with peak $M$. If somebody reports $R^*$, the peaks add up to at least $M$, so every agent gets the smaller of the own peak and a common cap. The $n$ shares add up to $M$, so the cap is at least $M/n$, and it is the share of every agent who reports $R^*$. Relative to a share of at least $M/n$, the preference $R^*$ ranks every other share as a strictly increasing preference does. So strategy-proofness and efficiency carry over from the uniform rule, and equal reports get equal shares.

**Theorem (Ching-Serizawa 1998), variable amount.** Let preferences be continuous weak orders on $[0,\infty]$, with single-peaked and single-plateaued preferences defined as above on this interval. Let a rule on a domain $\mathcal D$ assign an allocation of $M$ to each profile in $\mathcal D^N$ and each amount $M>0$, with the three axioms required for every $M$. The single-plateaued domain admits a rule that is strategy-proof, efficient and symmetric, and every domain that contains all single-peaked preferences and admits such a rule consists of single-plateaued preferences. Hence the single-plateaued domain is the unique maximal such domain. This holds even if symmetry only requires agents with equal preferences to be indifferent between their shares.

## Expansion

- Extend the uniform rule to single-plateaued preferences by applying it to suitably chosen points of the plateaus and verify the three axioms.
- For the necessity with a variable amount, let a domain contain all single-peaked preferences and one preference $R_0$ that is not single-plateaued, and choose the amount to fit $R_0$. Suppose first that $R_0$ ranks some share below a smaller one and below a larger one. Then there are shares $x<z$ that are indifferent, with all shares between them worse. Take $M=nz$ and construct a profile mixing $R_0$ with single-peaked preferences whose peak lies slightly above $z$.
- Show at that profile no allocation is simultaneously efficient, symmetric and immune to manipulation, so no admissible rule exists.
- Otherwise $R_0$ is indifferent on an interval outside its plateau. Take a maximal interval of this kind, let $M/n$ be its end nearer to the plateau, and let all agents have $R_0$. Efficiency and symmetry force the share $M/n$ for everyone, but then a small transfer between two agents hurts neither and helps one of them.
- For a fixed amount these profiles need not exist, as the example with $R^*$ shows.

## Depends on

- [Uniform rule for the division problem](uniform-rule-division-problem.md)

## Proof depends on

- [Uniform rule for the division problem](uniform-rule-division-problem.md)
- [Ching's characterization of the uniform rule](ching-uniform-rule-symmetry.md)

## Sources

- [Ching and Serizawa (1998), A maximal domain for the existence of strategy-proof rules, Journal of Economic Theory 78, 157-166](https://doi.org/10.1006/jeth.1997.2337)
- Mizobuchi and Serizawa (2006), Maximal domain for strategy-proof rules in allotment economies, Social Choice and Welfare 27, 195-210; [discussion paper version](http://www.iser.osaka-u.ac.jp/library/dp/2005/DP0628.pdf), Section 2.2, Theorem 2 and Corollary 3, for the setting with a variable amount and a proof
- [Massó and Neme (2001), Maximal domain of preferences in the division problem, Games and Economic Behavior 37](https://www.sciencedirect.com/science/article/abs/pii/S0899825601908504), abstract, on the maximal domain for a fixed amount
