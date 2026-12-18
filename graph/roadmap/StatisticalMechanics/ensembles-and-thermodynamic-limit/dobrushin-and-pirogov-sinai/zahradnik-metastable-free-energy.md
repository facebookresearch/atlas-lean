# Metastable free energy from the truncated contour pressure

In the setting of Zahradník’s truncated contour weights, fix $\lambda\in U$ and $q\in Q$. Write $e_q(\lambda)$ for the specific energy of the constant $q$ configuration, in the same dimensionless units as the contour energies. Assume that the model supplies, for every nonempty finite region $\Lambda\subset\mathbb Z^d$, including regions with holes, a finite list $\mathcal A_q(\Lambda)$ of admissible contour families, including the empty family. The ordinary diluted $q$-contour polymer construction gives such a list only when the complement of $\Lambda$ is connected. Keep that list unchanged and form

$$
Z_q^{\mathrm{tr}}(\Lambda,\lambda)=\sum_{\mathcal F\in\mathcal A_q(\Lambda)}\prod_{\Gamma\in\mathcal F}w^{\mathrm{tr}}_\lambda(\Gamma),
$$

with empty product $1$. Whenever the common limit over Van Hove exhaustions exists, define

$$
s_q(\lambda)=\lim_{\Lambda\uparrow\mathbb Z^d}\frac{\log Z_q^{\mathrm{tr}}(\Lambda,\lambda)}{|\Lambda|},\qquad h_q(\lambda)=e_q(\lambda)-s_q(\lambda).
$$

Here an exhaustion is Van Hove if, for each fixed positive distance, the fraction of sites in $\Lambda$ within that distance of its complement tends to zero. The number $h_q(\lambda)$ is the metastable free energy of label $q$.

## Depends on

- [Zahradník’s truncated contour weight](zahradnik-truncated-contour-weight.md)
- [Peierls condition for finite-range lattice interactions](peierls-condition-for-finite-range-lattice-interactions.md)
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md)

## Proof depends on

None.

## Sources

- M. Zahradník, "An alternate version of Pirogov–Sinai theory", Communications in Mathematical Physics 93 (1984), 559–581, doi:10.1007/BF01212295, §1.7, Definitions 3–4, equations (1.24)–(1.25), p. 564; §2.1, equation (2.3), pp. 570–571.
