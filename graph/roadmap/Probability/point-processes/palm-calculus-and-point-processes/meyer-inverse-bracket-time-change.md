# Meyer's inverse-bracket time change for unit jumps

Let $X^1,\ldots,X^n$, with $n\ge1$, be real martingales for the same filtration on a probability space, all starting at zero. Suppose they are purely discontinuous, with all jumps totally inaccessible and of size $+1$, and pairwise orthogonal. Here pure discontinuity means that the continuous martingale part vanishes, total inaccessibility means that jumps avoid predictable stopping times almost surely, and orthogonality means that distinct martingales have zero predictable covariation.

For each $i=1,\ldots,n$, set $A^i_t=\langle X^i,X^i\rangle_t$, the predictable quadratic variation. Assume $A^i_t\to\infty$ almost surely as $t\to\infty$ for every $i$. Use a separate right inverse for each clock:

$$
\tau^i_s=\inf\{t\ge0:A^i_t>s\},\qquad Q^i_s=X^i_{\tau^i_s},\qquad s\ge0.
$$

The formalization target is that $Q^1,\ldots,Q^n$ are independent compensated Poisson processes of rate one, meaning that the processes $(Q^i_s+s)_{s\ge0}$ are independent Poisson processes of rate one.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Poisson process](../poisson-processes/is-poisson-process.md)
- [Independence of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Poisson characterization by a unit bracket](unit-bracket-poisson-characterization.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Stochastic integral against a semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md)
- [Quadratic covariation of semimartingales](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md)

## Expansion

- Predictable covariation, orthogonality and totally inaccessible jumps.
- Inverse levels and flat intervals of the predictable brackets.
- Poisson martingale representation and time changes of stochastic integrals.
- Simultaneous jumps of distinct martingales.

## Sources

- P.-A. Meyer, *Démonstration simplifiée d’un théorème de Knight*, Séminaire de probabilités (Strasbourg) 5 (1971), 191–195, [Theorem 2′, p. 195](https://www.numdam.org/item/SPS_1971__5__191_0.pdf#page=6), with the inverse convention in the footnote on p. 191, the induction on pp. 192–193 and Theorems 1′ and 3′ on p. 194.
