# MTL formulas whose models all have large or unbounded variability

All formulas are interpreted over timed words on $\mathbb R_{\ge 0}$ with the continuous semantics of [MTL](metric-temporal-logic.md), and a timed word is a *model* of $\varphi$ if $\varphi$ holds at time $0$. A formula is *satisfiable* if it has a model over some finite set of propositions that contains those of the formula. Let $q, f, s$ be distinct propositions.

1. There is an algorithm that constructs for every $v \in \mathbb N$ a satisfiable MTL formula $\alpha_v$ over $\{q, s\}$ such that every model of $\alpha_v$ has more than $v$ positions with timestamps in the interval $(0, 1)$. Hence no model of $\alpha_v$ has [variability bounded by $v/V$](metric-temporal-logic.md) for any real $V \ge 1$.
2. There is a satisfiable MTL formula $\alpha_\infty$ over $\{q, f, s\}$ such that for every $n \in \mathbb N$ every model of $\alpha_\infty$ has more than $n$ positions with timestamps in the interval $(n, n+1)$. Hence no model of $\alpha_\infty$ has variability bounded by $v/V$ for any $v \in \mathbb N$ and any real $V \ge 1$.
3. If $\varphi$ and $\alpha$ are MTL formulas without common propositions, then $\varphi \wedge \alpha$ is satisfiable if and only if both $\varphi$ and $\alpha$ are.

Item 3 uses the continuous semantics: events that carry only new propositions do not change the truth of $\varphi$. In the pointwise semantics additional positions can change it.

## Depends on

- [Metric temporal logic](metric-temporal-logic.md)

## Expansion

A good expansion gives the three items separately. The formula of item 2 marks the integer times by $s$, repeats every event labelled $q$ one time unit later without the label $f$, and asks for an event labelled $f$ and $q$ in every unit interval.

## Sources

- C. A. Furia and P. Spoletini, *Bounded Variability of Metric Temporal Logic*, in 21st International Symposium on Temporal Representation and Reasoning (TIME 2014), IEEE, 2014, 155–163, <https://doi.org/10.1109/TIME.2014.18>, Section 2, in the numbering of arXiv:1306.2141v2 (not read; unverified), for the variability of timed words.

The main result is derived here.
