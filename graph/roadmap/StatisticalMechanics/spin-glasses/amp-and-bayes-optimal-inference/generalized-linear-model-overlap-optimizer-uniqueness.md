# Uniqueness of the generalized-linear-model overlap optimizer except at countably many rates

Assume the hypotheses of the replica-symmetric free-entropy theorem and suppose that $P_{\mathrm{out}}$ is informative. Define

$$
D^*:=\left\{\alpha>0:\text{the replica-symmetric variational formula has a unique optimizing overlap }q^*(\alpha)\right\}.
$$

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, SI Proposition 1).** The complement $\mathbb R_{>0}\setminus D^*$ is at most countable, and the map $\alpha\mapsto q^*(\alpha)$ is continuous on $D^*$.

The optimizer $q^*(\alpha)$ is unique even if more than one corresponding scalar parameter $r$ attains the two-variable variational formula.

## Depends on

- [Replica-symmetric potential and state-evolution fixed points of a generalized linear model](generalized-linear-model-replica-symmetric-potential.md)
- [Replica-symmetric free-entropy formula for high-dimensional generalized linear models](generalized-linear-model-replica-symmetric-free-entropy.md)

## Proof depends on

None.

## Expansion

Separate the convex-analysis ingredients in Appendix A.2: concavity of the limiting mutual-information value as a function of $\alpha$, the envelope theorem identifying differentiability with uniqueness of $I_{P_{\mathrm{out}}}(q)$ among optimizers, strict decrease of $I_{P_{\mathrm{out}}}$ for informative channels (SI Proposition 21), countability of the nondifferentiability set of a concave function, and continuity of $q^*$ on $D^*$.

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §2.1 and Appendix A.2, Proposition 1, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
