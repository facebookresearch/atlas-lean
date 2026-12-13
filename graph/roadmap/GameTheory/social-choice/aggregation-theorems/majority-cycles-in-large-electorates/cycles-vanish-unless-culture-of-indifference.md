# Majority cycles vanish unless the culture is indifferent

Let $C = \{a, b, c\}$ and let $p$ be a probability distribution on the strict weak orders over $C$ (asymmetric parts of complete preorders). For distinct $x, y \in C$ write $p_{xy}$ for the probability that an order drawn from $p$ ranks $x$ strictly above $y$. Suppose the population's weak majority relation is transitive: for every relabeling $\{x, y, z\} = \{a, b, c\}$, if $p_{xy} \ge p_{yx}$ and $p_{yz} \ge p_{zy}$ then $p_{xz} \ge p_{zx}$.

For $n \ge 1$ draw $n$ orders independently from $p$, let $N_{xy}$ be the number of drawn orders ranking $x$ above $y$, and let $c_n$ be the probability that $N_{ab} > N_{ba}$, $N_{bc} > N_{cb}$ and $N_{ca} > N_{ac}$, or that all three reversed strict inequalities hold. If $p_{xy} \ne p_{yx}$ for some pair $x \ne y$, then $c_n \to 0$ as $n \to \infty$.

## Remarks

The source phrases this as: the probability of cycles in infinite samples is positive only for a culture of indifference ($p_{ab} = p_{ba}$, $p_{bc} = p_{cb}$, $p_{ac} = p_{ca}$).

## Depends on

None.

## Proof depends on

- [L² weak law of large numbers](../../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)

## Sources

- I. Tsetlin, M. Regenwetter and B. Grofman, "The impartial culture maximizes the probability of majority cycles", *Social Choice and Welfare* 21 (2003), 387–398, <https://doi.org/10.1007/s00355-003-0269-z>; published version, on B. Grofman's UC Irvine page: <https://sites.socsci.uci.edu/~bgrofman/129%20Tsetlin%20et%20al.%202003.%20The%20Impartial%20Culture%20Maximizes%20the%20Probability...Soc.%20Choice.pdf>. Theorem 1, proved in the Appendix.
