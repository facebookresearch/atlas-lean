# Maskin monotonicity

Let $A$ be a set of alternatives and $V$ a set of voters. A [social choice function](../gibbard-satterthwaite-theorem/social-choice-function.md) $F$ sends each profile $P = (P_i)_{i \in V}$, a strict ranking $P_i$ of $A$ for every voter $i$, to an alternative $F(P)$. It is *Maskin monotone* if, for all profiles $P$ and $Q$ such that, for every voter $i$, every alternative that $i$ ranks below $F(P)$ at $P_i$ is also ranked below $F(P)$ at $Q_i$, the outcome is unchanged: $F(Q) = F(P)$.

## Remarks

The companion notion: $F$ is *single-voter monotone* if, whenever two profiles $P$ and $Q$ differ only in the ranking of one voter $i$ and $F(P) \ne F(Q)$, voter $i$ ranks $F(P)$ above $F(Q)$ at $P_i$ and $F(Q)$ above $F(P)$ at $Q_i$. It is stated in Lean by `MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted.IsSingleVoterMonotone`, which has no page yet. [Strategy-proofness is equivalent to single-voter and Maskin monotonicity](strategy-proofness-is-equivalent-to-single-voter-and-maskin-monotonicity.md) relates the two notions.

## Sources

- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007.
- Eitan Muller and Mark A. Satterthwaite, "The Equivalence of Strong Positive Association and Strategy-Proofness", Journal of Economic Theory, 1977.
