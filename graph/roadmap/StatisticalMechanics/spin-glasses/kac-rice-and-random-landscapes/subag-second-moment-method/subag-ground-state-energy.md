# Almost-sure ground-state energy from Subag's moment matching

The minimum energy density of every pure spherical $p$-spin model with $p\ge3$, for both odd and even $p$, converges almost surely to the negative zero of the annealed complexity.

Let

$$
\operatorname{GS}^N=\frac1N\min_{\sigma\in S^{N-1}(\sqrt N)}H_{N,p}(\sigma),
$$

and let $E_0(p)>E_\infty(p)$ be characterized by $\Theta_p(-E_0(p))=0$.

**Theorem (Subag, 2017, Appendix IV).** For every integer $p\ge3$,

$$
\operatorname{GS}^N\xrightarrow[N\to\infty]{\mathrm{a.s.}}-E_0(p).
$$

For the lower bound, the first-moment complexity and Markov's inequality exclude minima below $-E_0(p)-\varepsilon$. For the reverse bound, exponential second-moment matching and Paley–Zygmund show that a critical point below $-E_0(p)+\varepsilon$ is not exponentially unlikely. Gaussian Lipschitz concentration then forces $\mathbb E[\operatorname{GS}^N]\to-E_0(p)$, and its summable tail bound together with Borel–Cantelli yields the almost-sure limit.

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): the Hamiltonian and its critical points
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): the characterization of $E_0(p)$ and first-moment exclusion
- [Subag's exponential second-moment matching](subag-exponential-second-moment-matching.md): the matching exponential second-moment rate

## Proof depends on

- [The Paley–Zygmund inequality](../../../../Probability/concentration-inequalities/paley-zygmund.md): a non-exponentially-small existence probability above the limiting edge
- [Concentration of Lipschitz functions of Gaussian variables](../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): the Borell–TIS-type tail bound for $\operatorname{GS}^N$
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): upgrade of the summable concentration tails to almost-sure convergence
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): exponential absence below $-E_0(p)-\varepsilon$
- [Subag's exponential second-moment matching](subag-exponential-second-moment-matching.md): the reverse bound on the expected ground state

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), §1 after Eq. (1.8) and Appendix IV, Eqs. (12.1)–(12.2).
- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422); [arXiv:1003.1129v2](https://arxiv.org/abs/1003.1129v2), Theorem 2.12.
