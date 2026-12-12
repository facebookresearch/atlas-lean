# Entropy reduction of a feature

For a probability mass function $p$ on a finite type
$\alpha$ and a map $X : \alpha \to \beta$ to a finite type, the entropy reduction of $X$ is

$$R(\Omega, X) = H(\Omega) - H(\Omega \mid X),$$

where $H(\Omega)$ is the Shannon entropy of $p$ in bits and $H(\Omega \mid X)$ is the conditional
entropy of $p$ given $X$ (`featureConditionalEntropy`).

## Sources

- T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information Theory*, arXiv:1909.05744 (2019), Section 4.1 and Appendix G.
