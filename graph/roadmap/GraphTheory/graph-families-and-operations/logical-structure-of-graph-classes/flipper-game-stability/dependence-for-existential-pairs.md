# Monadic dependence for existential formulas on pairs

A class $\mathcal C$ of simple undirected graphs is *simply existentially
monadically dependent* if the following holds in every unary expansion of the
class, allowing unary predicates and constants. For each formula
$\varphi(x,y)=\exists\bar z\,\alpha(x,y,\bar z)$ with quantifier-free $\alpha$
and two single free variables, some positive integer $n$ excludes the following
configuration in every member of the expanded class:

- vertices $a_1,\ldots,a_n$ and a vertex $b_J$ for each $J\subseteq\{1,\ldots,n\}$;
- $\varphi(a_i,b_J)$ holds exactly when $i\in J$, for every $i$ and $J$.

The witness tuple $\bar z$ may be empty.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

None.

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, §2.1, pp. 9–10.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, Theorem 5(2), p. 128:5, and §2 on dependence and unary expansions, pp. 128:7–8.
