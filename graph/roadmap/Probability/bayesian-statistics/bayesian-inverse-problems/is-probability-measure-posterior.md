# The posterior is a probability measure

If $Z = \int \exp(-\Phi) \, d\mu_0 > 0$, the posterior $Z^{-1} \exp(-\Phi) \, \mu_0$ has total
mass one. Since $Z$ is read as $0$ when $\exp(-\Phi)$ is not $\mu_0$-integrable (see
[the normalising constant](normalizer.md)), $Z > 0$ forces integrability; the source uses
$0 < Z < \infty$, and integrability is derived here.

## Sources

- Masoumeh Dashti and Andrew M. Stuart, *The Bayesian approach to inverse problems*, in *Handbook of Uncertainty Quantification*, Springer (2017), 311–428, DOI 10.1007/978-3-319-12385-1_7; numbering of arXiv:1302.6989v4 (2015), Theorem 4.3 (the conclusion that $\mu^y$ is well defined once $0 < Z(y) < \infty$).
