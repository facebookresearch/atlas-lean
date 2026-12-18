# Sahai–Vadhan: Statistical Difference is complete for SZK

Sahai and Vadhan found a natural complete problem for statistical zero knowledge: deciding whether two efficiently samplable distributions are statistically close or far.

**Theorem (Sahai–Vadhan, 2003).** For constants $0 < \beta < \alpha^2 < 1$, the promise problem $\mathrm{SD}^{\alpha,\beta}$ takes as input two Boolean circuits $X, Y$ with the same number $m$ of input bits and the same number of output bits, viewed as samplers of distributions on their outputs; YES instances satisfy $\Delta(X, Y) \ge \alpha$ and NO instances satisfy $\Delta(X,Y) \le \beta$, where $\Delta$ is total variation distance. Then for all such constants $\mathrm{SD}^{\alpha,\beta}$, in particular $\mathrm{SD}^{2/3, 1/3}$, is complete for $\mathrm{SZK}$ under polynomial-time Karp reductions. Consequently $\mathrm{SZK}$ is closed under complement, and every problem in $\mathrm{SZK}$ has a two-message honest-verifier statistical zero-knowledge proof.

## Expansion

Membership uses a protocol in which the verifier sends a sample from $X$ or $Y$ at random and the prover guesses which; this is honest-verifier SZK when $\Delta$ is large, after a polarization lemma that pushes $(\alpha, \beta)$ to $(1 - 2^{-k}, 2^{-k})$ by direct products and XOR constructions. Hardness reduces any honest-verifier SZK proof to SD by comparing the simulator's output distribution with a hybrid in which the verifier's coins are re-randomized; entropy-difference arguments relate the two.

Key unstated prerequisites needed before this node is ready for formalization:

- Total variation distance of circuit-sampled distributions and the polarization lemma.
- Equivalence of honest-verifier and general statistical zero knowledge.

## Depends on

- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](promise-szk-and-hvszk.md)

## Proof depends on

- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](promise-szk-and-hvszk.md)
- [Berman–Degwekar–Rothblum–Vasudevan: statistical difference beyond the polarizing regime α² ≤ β < α](statistical-difference-beyond-polarizing-regime.md)
- [Goldreich–Sahai–Vadhan: honest-verifier SZK equals general SZK](honest-verifier-szk-equals-general-szk.md)

## Sources

- A. Sahai and S. Vadhan, "A complete problem for statistical zero knowledge", Journal of the ACM 50(2) (2003), 196–249, [doi:10.1145/636865.636868](https://doi.org/10.1145/636865.636868) (main theorem, stated in the abstract and Section 1).
