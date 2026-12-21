# Time reversal exchanges the stable and unstable Jacobians

Reversing time turns the unstable directions into the stable ones, inverts the phase-space contraction over a window and changes the sign of the entropy production.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md), with $\sigma(x) = -\log|\det D\Phi(x)|$, $\langle\sigma\rangle_+ > 0$ and the dimensionless entropy production $p_\tau$ over a window of even length $\tau$. Write $\Lambda(x) = |\det D\Phi(x)|$, and write $\Lambda_u(x)$ and $\Lambda_s(x)$ for the absolute values of the determinants of $D\Phi(x)$ restricted to the unstable and to the stable subspace at $x$, as maps onto the corresponding subspaces at $\Phi(x)$. For the window centred at $x$ put

$$
\Lambda_\tau(x) = \prod_{k=-\tau/2}^{\tau/2-1}\Lambda(\Phi^k x) , \qquad
\Lambda_{u,\tau}(x) = \prod_{k=-\tau/2}^{\tau/2-1}\Lambda_u(\Phi^k x) ,
$$

and likewise $\Lambda_{s,\tau}$, so that $\Lambda_{u,\tau}(x)$ is the expansion of $\Phi^\tau$ as a map of the unstable manifold at $\Phi^{-\tau/2}x$ onto the one at $\Phi^{\tau/2}x$. Then:

1. $i W^u_x = W^s_{ix}$ for every $x$, so the stable and unstable dimensions are equal and the dimension of $M$ is even;
2. $\Lambda(x)\,\Lambda(i\Phi x) = 1$ and $\Lambda_u(x) = \Lambda_s(i\Phi x)^{-1}$;
3. over the centred window, $\Lambda_{s,\tau}(ix) = \Lambda_{u,\tau}(x)^{-1}$, hence $\Lambda_{u,\tau}(ix)^{-1} = \Lambda_{s,\tau}(x)$;
4. $p_\tau(ix) = -p_\tau(x)$;
5. the forward and the backward average contraction rates coincide, so the system is dissipative for $\Phi$ exactly when it is for $\Phi^{-1}$;
6. $\Lambda_\tau(x) = \Lambda_{u,\tau}(x)\,\Lambda_{s,\tau}(x)\,\chi_\tau(x)$, where $\chi_\tau(x)$ is the ratio of the sines of the angles between the stable and the unstable subspace at $\Phi^{\tau/2}x$ and at $\Phi^{-\tau/2}x$, and $B^{-1} \le \chi_\tau(x) \le B$ for a constant $B$ that depends on neither $x$ nor $\tau$, by the transversality of the two subspaces.

Part 2 follows by differentiating $i\Phi = \Phi^{-1}i$ and taking absolute determinants, $i$ being an isometry; its first identity is the relation $\sigma(i\Phi x) = -\sigma(x)$ of the definition page. Part 3 holds because $i$ is an isometry and carries unstable manifolds to stable ones: a surface element on the unstable manifold at $\Phi^{-\tau/2}x$ and its image under $\Phi^\tau$, which lies at $\Phi^{\tau/2}x$, have images under $i$ of the same areas, lying on the stable manifolds at $\Phi^{\tau/2}ix$ and at $\Phi^{-\tau/2}ix$, so the expansion of one is the contraction of the other.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)

## Proof depends on

None.

## Sources

- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860); numbering of arXiv:chao-dyn/9501015v1: §6, equation (6.1) for part 1; §7, equation (7.5) with the isometry argument that follows it for parts 3 and 4, which that argument places at the end points $\Phi^{\pm\tau/2}$ of the centred window; and the paragraph after (7.6) for the ratio of the sines of the angles at $\Phi^{-\tau/2}x$ and $\Phi^{\tau/2}x$ in part 6.
- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §1, equation (1.1) and the bound on the ratio of the sines, there for the forward window; §2, Remarks 1 and 2 after Definition (B) and footnote 6 of §4 on the window over which $\Lambda_{u,\tau}$ is taken. Those two remarks write the one-step relations as $\Lambda(x) = \Lambda(ix)^{-1}$ and $\Lambda_u(x) = \Lambda_s(ix)^{-1}$; part 2 states them at $i\Phi x$, as differentiating $i\Phi = \Phi^{-1}i$ gives and as the definition page's $\sigma(i\Phi x) = -\sigma(x)$ requires, since $\sigma(ix) = -\sigma(x)$ for every $x$ would make $\sigma$ invariant under $\Phi$, hence constant and so zero, against dissipativity.
