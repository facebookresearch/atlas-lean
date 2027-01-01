# A volume comparison for contours changed by truncation

Consider Zahradník’s truncated contour weights and metastable free energies with reference label set $Q$ and Peierls constant $\tau>0$. Fix $\lambda\in U$ at which the Van Hove limit defining the truncated contour pressure exists for every $m\in Q$, and choose a contour $\Gamma$ with exterior label $q\in Q$. Let $N=|\operatorname{supp}\Gamma|>0$, and let $M$ count the sites in all finite complementary components of its support, using the contour model’s connectivity. Write $e_q=e_q(\lambda)$ for the reference specific energy, $h_q=h_q(\lambda)$ for its metastable free energy, and $h_0=\min_{m\in Q}h_m(\lambda)$. Let $\Phi(\Gamma)\ge\tau N$ be the dimensionless contour energy before forming the partition-function ratio. Take the positive full and reduced contour partition sums $A,B$ as inputs, with $\exp(-\Psi_\lambda(\Gamma))=A/B$. The truncation at the contour-functional cutoff $(\tau/2)N$ changes the ordinary weight exactly when $w^{\mathrm{tr}}_\lambda(\Gamma)\ne A/B$. Suppose that for some $0\le C<\tau/6$ the sums satisfy

$$
A\le \exp(-\Phi(\Gamma)-e_qN-h_0M+2CN),\qquad B\ge \exp(-e_qN-h_qM-CN).
$$

If truncation changes the ordinary weight, then

$$
(h_q-h_0)M\ge\Phi(\Gamma)-(\tfrac{\tau}{2}+3C)N\ge(\tfrac{\tau}{2}-3C)N.
$$

Thus under these comparison bounds the weight cannot change when $h_q=h_0$.

## Depends on

- [Zahradník’s truncated contour weight](zahradnik-truncated-contour-weight.md)
- [Metastable free energy from the truncated contour pressure](zahradnik-metastable-free-energy.md)
- [Peierls condition for finite-range lattice interactions](peierls-condition-for-finite-range-lattice-interactions.md)
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md)

## Proof depends on

None.

## Sources

- M. Zahradník, "An alternate version of Pirogov–Sinai theory", Communications in Mathematical Physics 93 (1984), 559–581, doi:10.1007/BF01212295, §1.6, equation (1.14), p. 562; §1.8, proof of part (i) of the §1.7 theorem, equations (1.30)–(1.33), p. 565.
