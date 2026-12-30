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

- [Canonical anticommutation relations](finite-fermionic-fock-space/canonical-anticommutation-relations.md)

## Expansion

A good expansion gives a page to the identity $\sum_j \mathcal E_Q(a_j x) = (k-2)\,\mathcal E_Q(x)$, as each pair annihilator commutes with every $a_j$, and one to the bound $O(x) \le d$, by the Gram matrix of the vectors $a_j^* \psi$ for a unit vector $\psi$ of the kernel. The first also needs the number identity $\sum_j a_j^* a_j = k$ on $S_{Q,k}$, which follows from the action of the annihilators on the occupation basis, and the second that $V V^*$ and $V^* V$ have the same nonzero eigenvalues, for the matrix $V$ with columns $a_j^* \psi$.

## Related topics

- [Laughlin charge gap bounds the rescaled neutral gap](spherical-laughlin-charge-neutral-gap-comparison.md)

## Sources

- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>; Theorem 2.1(I), with (2.4) and (2.5), for the recursion, and Lemma 2.3, for the overlap bound, numbers from arXiv:2507.18814v1 (not read; unverified). The form given here and its proof are derived here.
