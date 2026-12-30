# Particle-removal bound for spherical Laughlin sector energies

Use the notation of the [spherical Laughlin sector energies and gaps](spherical-laughlin-sector-energies.md). Let $Q \in \mathbb N$ and $k \ge 2$, let $d$ be the complex dimension of the kernel $K_{Q,k-1}$, and for $x$ in the $k$-particle sector $S_{Q,k}$ put

$$
O(x) = \sum_{j=0}^{Q} \bigl\|\operatorname{proj}_{K_{Q,k-1}} a_j x\bigr\|^2 .
$$

Then for every unit vector $x \in U_{Q,k}$

$$
(k - 2)\,\mathcal E_Q(x) \ge \Delta_{\mathrm n}(Q, k-1)\,\bigl(k - O(x)\bigr) \qquad\text{and}\qquad O(x) \le d .
$$

In particular, if $K_{Q,k-1}$ is a line, then $(k-2)\,E_0(Q,k) \ge (k-1)\,\Delta_{\mathrm n}(Q,k-1)$ whenever $U_{Q,k}$ is not empty.

## Depends on

- [Spherical Laughlin sector energies and gaps](spherical-laughlin-sector-energies.md)

## Proof depends on

- [Pair energy after removing one particle](finite-fermionic-fock-space/pair-energy-after-removing-one-particle.md), with the pair annihilators $P_{Qp}$ for the $Q+1$ modes $0,\dots,Q$
- [Removing one particle and the overlap with a subspace](finite-fermionic-fock-space/removing-one-particle-and-the-overlap-with-a-subspace.md), with $K=K_{Q,k-1}$

## Expansion

The two steps have pages, listed above, for every Hamiltonian that is a sum of terms $P^*P$ with pair annihilators $P$, and for every subspace. It remains to compare the statement with Theorem 2.1(I) and Lemma 2.3 of the article cited below.

## Related topics

- [Laughlin charge gap bounds the rescaled neutral gap](spherical-laughlin-charge-neutral-gap-comparison.md)

## Sources

- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>; Theorem 2.1(I), with (2.4) and (2.5), for the recursion, and Lemma 2.3, for the overlap bound, numbers from arXiv:2507.18814v1 (not read; unverified). The form given here and its proof are derived here.
