# Uniqueness of the generalized-linear-model overlap optimizer except at countably many rates

Assume the hypotheses of the replica-symmetric free-entropy theorem and suppose that the conditional output law is not almost everywhere constant in the Gaussian input: for a set of outputs $y$ of positive $\nu$-measure, the density $P_{\mathrm{out}}(y\mid\cdot)$ is not almost everywhere constant under the Gaussian law. Here $\nu$ is the output reference measure. Define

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

- Prove that $h(\alpha)=\inf_{q\in[0,\rho]}\big\{\alpha I_{P_{\mathrm{out}}}(q)+\sup_{r\ge0}\big(I_{P_0}(r)-\frac r2(\rho-q)\big)\big\}$, with $I_{P_0}$ and $I_{P_{\mathrm{out}}}$ the mutual informations of the two scalar channels, is concave on $(0,\infty)$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix A.2).
- Prove that $h$ is differentiable at $\alpha$ if and only if $I_{P_{\mathrm{out}}}$ takes one value on the minimizers $q$ in $h(\alpha)$, and that then $h'(\alpha)=I_{P_{\mathrm{out}}}(q^*(\alpha))$ (used without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix A.2, citing Milgrom and Segal, 2002, *Envelope theorems for arbitrary choice sets*, Corollary 4).
- Prove that $\Psi_{P_{\mathrm{out}}}$ is strictly increasing on $[0,\rho]$ when the conditional output law is not almost everywhere constant in the Gaussian input as specified above (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 21).
- Prove that a concave function on $(0,\infty)$ is differentiable outside a countable set (used without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix A.2).
- Prove that $\alpha\mapsto q^*(\alpha)$ is nondecreasing and continuous on $D^*$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix A.2).

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §2.1 and Appendix A.2, Proposition 1, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
