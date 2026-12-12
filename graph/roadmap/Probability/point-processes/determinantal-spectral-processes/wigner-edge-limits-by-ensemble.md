# Wigner edge limits in the subexponential and sharp-tail regimes

Edge universality compares the extreme eigenvalues of a random matrix with those of a Gaussian ensemble. The statements for generalized Wigner ensembles and for real Wigner matrices with identically distributed entries use different assumptions.

- **Subexponential generalized Wigner ensembles.** The [edge comparison theorem for generalized Wigner matrices](../../high-dimensional-probability/wigner-s-semicircle-law/dyson-bm-bulk-and-edge-universality/edge-dyson-bm-relaxation-and-tracy-widom-universality.md) specifies the normalized variance profile and compares the rescaled eigenvalues with the GOE in the real symmetric class or the GUE in the complex Hermitian class. The [GUE edge limit](gue-edge-scaling-tracy-widom-limit.md) describes the largest eigenvalue in the Gaussian unitary case.
- **Identically distributed real entries.** The [sharp tail criterion for the real Wigner upper edge](sharp-real-wigner-edge-tail-criterion.md) concerns the largest eigenvalue, centered at $2$ and scaled by $N^{2/3}$, with the entries of the matrix divided by $\sqrt N$. It states the tail condition directly rather than assuming a finite fourth moment.

## Ingredients of the edge comparison

- The [entrywise and averaged local semicircle law](../../high-dimensional-probability/wigner-s-semicircle-law/local-laws-and-rigidity/entrywise-and-averaged-local-semicircle-law.md) controls the resolvent entries and its normalized trace; [eigenvalue rigidity](../../high-dimensional-probability/wigner-s-semicircle-law/local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md) controls deviation from the classical locations. The [isotropic local law](../../high-dimensional-probability/wigner-s-semicircle-law/local-laws-and-rigidity/isotropic-local-semicircle-law.md) is a related estimate for resolvent bilinear forms, not a separate hypothesis of the edge comparison.
- [Edge Green function comparison](../../high-dimensional-probability/wigner-s-semicircle-law/dyson-bm-bulk-and-edge-universality/green-function-comparison-theorem.md) records the appropriate comparison of normalized ensembles. Its edge statement uses two-moment matching under its own hypotheses.
- The [Dyson Brownian motion and local relaxation route](../../high-dimensional-probability/wigner-s-semicircle-law/dyson-bm-bulk-and-edge-universality/local-relaxation-flow-and-three-step-universality.md) separates the short-time Gaussian perturbation from its removal. The proof of the generalized Wigner edge comparison uses those as distinct steps.

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Definition 2.6, Theorem 2.7 and §5; [authors' copy](https://cims.nyu.edu/~bourgade/papers/BetaEdge.pdf).
- L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), 1435–1515, [DOI](https://doi.org/10.1016/j.aim.2011.12.010), as cited in the rigidity and Green function comparison pages.
- A. Soshnikov, *Universality at the edge of the spectrum in Wigner random matrices*, Comm. Math. Phys. 207 (1999), 697–733, [DOI](https://doi.org/10.1007/s002200050743), historical reference for the edge limit.
- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173, [DOI](https://doi.org/10.1215/00127094-2414767); the real-symmetric criterion is stated in S. Diaconu, *More limiting distributions for eigenvalues of Wigner matrices*, Ann. Probab. 51 (2023), 774–804, §1, pp. 774–775, [journal PDF](https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2F22-AOP1614).
