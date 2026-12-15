# Time reversal exchanges the stable and unstable Jacobians

Reversing time turns the unstable directions into the stable ones, inverts the phase-space contraction and changes the sign of the entropy production over any window.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md), with $\sigma(x) = -\log|\det D\Phi(x)|$, $\langle\sigma\rangle_+ > 0$ and the dimensionless entropy production $p_\tau$ over a window of even length $\tau$. Write $\Lambda(x) = |\det D\Phi(x)|$, and write $\Lambda_u(x)$ and $\Lambda_s(x)$ for the absolute values of the determinants of $D\Phi(x)$ restricted to the unstable and to the stable subspace at $x$, as maps onto the corresponding subspaces at $\Phi(x)$; write $\Lambda_{u,\tau}$ and $\Lambda_{s,\tau}$ for the corresponding quantities of $\Phi^\tau$ as a map from $\Phi^{-\tau/2}x$ to $\Phi^{\tau/2}x$. Then

1. $i W^u_x = W^s_{ix}$ for every $x$, so the stable and unstable dimensions are equal and the dimension of $M$ is even;
2. $\Lambda(ix) = \Lambda(x)^{-1}$ and $\Lambda_u(x) = \Lambda_s(ix)^{-1}$, hence $\Lambda_{u,\tau}(ix) = \Lambda_{s,\tau}(x)^{-1}$;
3. $p_\tau(ix) = -p_\tau(x)$;
4. the forward and the backward average contraction rates coincide, so the system is dissipative for $\Phi$ exactly when it is for $\Phi^{-1}$;
5. $\Lambda_\tau(x) = \Lambda_{u,\tau}(x)\,\Lambda_{s,\tau}(x)\,\chi_\tau(x)$, where $\chi_\tau(x)$ is the ratio of the sines of the angles between the stable and the unstable subspace at $\Phi^{\tau}x$ and at $x$, and $B^{-1} \le \chi_\tau(x) \le B$ for a constant $B$ that depends on neither $x$ nor $\tau$, by the transversality of the two subspaces.

Part 2 holds because $i$ is an isometry: a surface element on $W^u_x$ and its image under $\Phi^\tau$ have images under $i$ of the same area on $W^s_{ix}$, so the expansion rate of one is the contraction rate of the other.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)

## Proof depends on

None.

## Sources

- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §1, equation (1.1) with the bound on the ratio of sines, and §2, the two remarks that follow Definition (B), together with footnote 6 of §4 on the window over which $\Lambda_{u,\tau}$ is taken.
- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860); numbering of arXiv:chao-dyn/9501015v1: §6, equation (6.1), and §7, equation (7.5) with the isometry argument that follows it.
