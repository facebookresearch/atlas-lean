# Friedgut–Kalai–Keller–Nisan: quantitative Gibbard–Satterthwaite for three alternatives

For a social choice function on three alternatives that is $\varepsilon$-far from every dictatorship and from having only two alternatives in its range, the manipulation powers of the voters sum to at least $C \varepsilon^6$, and to at least $C' \varepsilon^2$ if it is neutral, under uniformly random profiles.

**Theorem (Friedgut, Kalai, Keller and Nisan, 2011).** Let $L_3$ be the set of the $6$ linear orders of three alternatives and $n \ge 1$. A *social choice function* (SCF) is a map $F : (L_3)^n \to \{1, 2, 3\}$. At a profile $x = (x_1, \dots, x_n)$, a ranking $x'_i \in L_3$ is a *profitable manipulation* by voter $i$ if voter $i$'s true order $x_i$ ranks $F(x'_i, x_{-i})$ above $F(x_i, x_{-i})$; the profile is *manipulable* if some voter has a profitable manipulation there. The *manipulation power* $M_i(F)$ is the probability that $x'_i$ is a profitable manipulation by voter $i$ at $x$ when $x_1, \dots, x_n, x'_i$ are independent and uniform on $L_3$. Profiles are uniform (impartial culture); the distance of $F$ from a function $G$ is $\Pr[F(x) \ne G(x)]$, a *dictatorship* is a function $x \mapsto$ top choice of $x_i$ for a fixed $i$, and the distance of $F$ from having only two alternatives in its range is $\min_a \Pr[F(x) = a]$. $F$ is *neutral* if $F(\pi x) = \pi(F(x))$ for every permutation $\pi$ of the alternatives, where $\pi x$ applies $\pi$ to every voter's order. There are universal constants $C, C' > 0$ such that for every $\varepsilon > 0$ and every $n$:

1. If $F$ has distance at least $\varepsilon$ from every dictatorship and from having only two alternatives in its range, then $\sum_{i=1}^n M_i(F) \ge C \varepsilon^6$.
2. If moreover $F$ is neutral, then $\sum_{i=1}^n M_i(F) \ge C' \varepsilon^2$.

For a neutral $F$ each alternative is elected with probability exactly $\tfrac13$ under uniform profiles, so its distance from having two alternatives in its range is $\tfrac13$ and part 2 applies whenever $\varepsilon \le \tfrac13$ and $F$ is $\varepsilon$-far from every dictatorship. Since a profile at which voter $i$'s uniform alternative report is profitable is manipulable, $\Pr[x \text{ manipulable}] \ge \max_i M_i(F) \ge \frac1n \sum_i M_i(F)$; hence a uniformly random profile is manipulable with probability at least $C \varepsilon^6 / n$, and at least $C' \varepsilon^2 / n$ in the neutral case. These are weaker corollaries of the stated bounds. The constant $C$ obtained is extremely small, while $C'$ is of reasonable size.

## Expansion

The proof has three steps. First, a directed isoperimetric inequality on $\{0, 1, 2\}^n$, proved with Harris's correlation inequality, shows that if $\sum_i M_i(F)$ is small then $F$ depends little on irrelevant alternatives: changing voters' preferences between other alternatives while keeping their preferences between $a$ and $b$ rarely changes the outcome from $a$ to $b$. Second, from such an $F$ one builds a generalized social welfare function $G$ on three alternatives that satisfies independence of irrelevant alternatives, has small probability of a cyclic (paradoxical) social preference, and whose distances from dictatorships and from always ranking one alternative first or last are close to the corresponding distances of $F$; if $F$ is neutral, so is $G$. Third, quantitative versions of Arrow's theorem (Mossel's and Keller's in general, Kalai's in the neutral case) force $G$ to be close to a dictatorship or to ranking one alternative at the top or bottom, contradicting the distance assumptions. Neutrality is used only to make Kalai's stronger quantitative Arrow theorem applicable to $G$, not to write $F$ directly as a function of pairwise comparisons.

Key unstated prerequisites needed before this node is ready for formalization:

- SCFs on $(L_3)^n$, profitable manipulations, manipulation power under the uniform measure, and the two distance notions.
- The directed isoperimetric inequality on $\{0,1,2\}^n$ and Harris's inequality.
- Generalized social welfare functions, the independence of irrelevant alternatives condition, and the quantitative Arrow theorems of Kalai, Mossel and Keller.

## Depends on

- [Gibbard–Satterthwaite theorem](../gibbard-satterthwaite-theorem/gibbard-satterthwaite.md)

## Proof depends on

- [Gibbard–Satterthwaite theorem](../gibbard-satterthwaite-theorem/gibbard-satterthwaite.md)
- [Arrow's impossibility theorem for strict preferences](../arrow-s-impossibility-theorem/arrow-impossibility.md)
- [Harris inequality](../../../Probability/correlation-inequalities/harris-fkg-bk/harris-inequality/harris-inequality.md)

## Sources

- Ehud Friedgut, Gil Kalai, Nathan Keller and Noam Nisan, "A quantitative version of the Gibbard–Satterthwaite theorem for three alternatives", SIAM Journal on Computing 40(3) (2011), 934–952, [https://doi.org/10.1137/090756740](https://doi.org/10.1137/090756740) (main theorem; numbered locators on the next bullet).
- Ehud Friedgut, Gil Kalai, Nathan Keller and Noam Nisan, "A quantitative version of the Gibbard–Satterthwaite theorem for three alternatives", arXiv version, [https://arxiv.org/abs/1105.5129v1](https://arxiv.org/abs/1105.5129v1) (Definitions 1.2–1.4 and Theorem 1.5 in Section 1, with the three-step outline; Sections 3–5 for the proof; Remark 5.2 on the constants).
