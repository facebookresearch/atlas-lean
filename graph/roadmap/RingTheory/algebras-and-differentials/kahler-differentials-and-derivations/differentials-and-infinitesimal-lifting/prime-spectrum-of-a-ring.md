# Prime spectrum and residue fields of a ring

Let $A$ be a commutative ring with identity. Its prime spectrum $\operatorname{Spec}A$ is the set of proper prime ideals of $A$. The Zariski topology on this set has as its closed sets the subsets

$$
V(I)=\{\mathfrak p\in\operatorname{Spec} A:I\subseteq\mathfrak p\},
$$

where $I$ ranges over the ideals of $A$. For $g\in A$, the principal open $D(g)$ is the set of primes not containing $g$. These opens form a basis. If $A_g=A[1/g]$ is the localization at the powers of $g$, contraction of primes along $A\to A_g$ gives a homeomorphism $\operatorname{Spec}A_g\to D(g)$, where $D(g)$ has the subspace topology.

For each $\mathfrak p\in\operatorname{Spec} A$, write $A_{\mathfrak p}=(A\setminus\mathfrak p)^{-1}A$. The residue field at $\mathfrak p$ is

$$
\kappa(\mathfrak p)=A_{\mathfrak p}/\mathfrak pA_{\mathfrak p}\cong\operatorname{Frac}(A/\mathfrak p),
$$

where $\operatorname{Frac}$ is the fraction field of the indicated integral domain. For the zero ring the spectrum is empty, so there are no residue fields at points.

## Sources

- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.17, “The spectrum of a ring,” Definitions 10.17.1 and 10.17.3 and Lemma 10.17.2 (the Zariski basis and the empty-spectrum case), <https://stacks.math.columbia.edu/tag/00DY>; Lemma 10.17.6 (localization at one element), <https://stacks.math.columbia.edu/tag/00E4>.
- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.3, “Basic notions,” items (65), (66), (69), and (70) (localization and the residue field of a prime), <https://stacks.math.columbia.edu/tag/00AR>.
