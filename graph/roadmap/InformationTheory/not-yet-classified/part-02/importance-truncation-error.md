# Truncation bound for the mean absolute error of ordinary importance sampling

Let $\nu\ll\mu$ be probability laws on a finite alphabet, let $f$ be real-valued,
and let $\rho$ be the target-to-proposal mass ratio, taken as zero at null proposal
atoms. For $n>0$ independent proposal draws, the sample average of $\rho f$ has
mean absolute error for $\mathbb E_\nu f$ at most
$\sqrt{K\mathbb E_\nu[f^2]/n}+2\mathbb E_\nu[|f|\mathbf1_{\{\rho>K\}}]$
for every $K>0$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part III, Exercise III.28(a), p. 337, asks for a mean-error bound and prints a tail probability under the proposal. The finite-law bound here uses a target-law absolute tail moment and an arbitrary likelihood cutoff; it does not assert the printed proposal-tail formula. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
