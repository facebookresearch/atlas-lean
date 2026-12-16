# Pirogov–Sinai contour partition function as a polymer model

After blocking a finite-range model to range one, its restricted boundary-conditioned partition function is exactly a hard-core polymer gas of contours of one exterior type.

Start with $\Phi=\Phi^{(0)}+W$. Blocking into cubes converts the model, without losing its pressure information, to one with $r(\Phi^{(0)})=1$, $r(W)\le1$, and constant ground states

$$
\mathcal G_{\mathrm{per}}(\Phi^{(0)})
 =\{\eta^{(1)},\ldots,\eta^{(m)}\}.
$$

Use the incorrect-site construction with $r_*=1$. A contour is a pair $\gamma=(\operatorname{supp}\gamma,\omega_\gamma)$ consisting of a connected component of $\Gamma(\omega)$ and the spins on it. The unbounded component of $(\operatorname{supp}\gamma)^c$ is $\operatorname{ext}\gamma$. Each complement component $A$ is labelled by the unique $q$ for which $\omega$ agrees with $\eta^{(q)}$ on the *exterior* boundary $\partial_{\mathrm{ex}}A$. The label of $\operatorname{ext}\gamma$ is the type of $\gamma$; write $\mathcal C^q$ for the contours of type $q$ and $\operatorname{int}_{q'}\gamma$ for the union of bounded components labelled $q'$.

A contour in a configuration is *external* when its support is not contained in the interior of any other contour of that configuration. Connectedness uses $\ell^\infty$ adjacency, and a set is *$c$-connected* when its complement is connected. For a finite $c$-connected $\Lambda\Subset\mathbb Z^d$, let $\Omega^q_\Lambda$ be the configurations with $\eta^{(q)}$ boundary condition that also satisfy

$$
d_\infty(\Gamma(\omega),\Lambda^c)>1.
$$

Define the restricted partition function and its normalized version by

$$
Z^q_\Phi(\Lambda)
 =\sum_{\omega\in\Omega^q_\Lambda}e^{-\beta H_{\Lambda;\Phi}(\omega)},
\qquad
Z^q_\Phi(\Lambda)
 =e^{-\beta H_{\Lambda;\Phi}(\eta^{(q)})}\Xi^q_\Phi(\Lambda).
$$

Two type-$q$ contours are compatible when their supports have $\ell^\infty$-distance greater than $1$.

**Contour representation.** There are recursively defined nonnegative weights $w^q(\gamma)$ such that

$$
\Xi^q_\Phi(\Lambda)
 =\sum_{\substack{\mathcal A\subset\mathcal C^q\\
                   \mathcal A\text{ pairwise compatible}\\
                   \operatorname{supp}\gamma\subset\Lambda,\\
                   d_\infty(\operatorname{supp}\gamma,\Lambda^c)>1}}
   \prod_{\gamma\in\mathcal A}w^q(\gamma).
$$

Extend $\omega_\gamma$ by the ground state matching each complement label, so that $\gamma$ is its only contour, and define the surface energy by

$$
\lVert\gamma\rVert
 =\sum_{A\subset\operatorname{supp}\gamma}
   \bigl(\Phi_A(\omega_\gamma)-\Phi_A(\eta^{(q)})\bigr).
$$

The recursive weight is

$$
w^q(\gamma)
 =e^{-\beta\lVert\gamma\rVert}
  \prod_{q'=1}^m
  \frac{Z^{q'}_\Phi(\operatorname{int}_{q'}\gamma)}
       {Z^q_\Phi(\operatorname{int}_{q'}\gamma)}.
$$

Thus the hard-core relation is pairwise and geometric, while nesting and interior labels enter through the recursively defined weights.

## Depends on

- [Peierls condition for finite-range lattice interactions](peierls-condition-for-finite-range-lattice-interactions.md): periodic ground states, fixed thickened and exterior boundaries, and connected components
- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-volume boundary-conditioned partition functions

## Proof depends on

- [Peierls condition for finite-range lattice interactions](peierls-condition-for-finite-range-lattice-interactions.md): contour supports and ground-state labels
- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-volume Hamiltonians and restricted boundary-conditioned partition functions

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, §§7.2.5–7.3.2, Lemmas 7.19–7.20, Definitions 7.18, 7.21, and 7.22, and equations (7.23)–(7.35), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
