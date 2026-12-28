# Four-dimensional N-extended super-Poincaré Lie superalgebra with central charges

For an integer $\mathcal{N}\ge1$, the $\mathcal{N}$-extended super-Poincaré algebra has $\mathcal{N}$ pairs of Weyl spinor generators $Q^I_\alpha$, $\bar Q_{I\dot\beta}$,
whose anticommutators are translations and antisymmetric central charges.

**Conventions.** Use the conventions of the [$\mathcal{N}=1$ super-Poincaré algebra](super-poincare-lie-superalgebra.md): the metric $\eta=\mathrm{diag}(1,-1,-1,-1)$, the
matrices $\sigma^\mu$, the complexified Poincaré algebra $\mathfrak{p}_{\mathbb{C}}$ with translations $P_\mu$, and the left- and right-handed Weyl spinor
representations $S$ and $\bar S$ of the Lorentz algebra. Let $\varepsilon$ be antisymmetric with $\varepsilon_{12}=\varepsilon_{\dot1\dot2}=1$.

**Definition.** The $\mathcal{N}$-extended super-Poincaré algebra with central charges is the complex Lie superalgebra
$\mathfrak{s}_{\mathcal{N}}=\mathfrak{s}_{\bar0}\oplus\mathfrak{s}_{\bar1}$ with even part $\mathfrak{s}_{\bar0}=\mathfrak{p}_{\mathbb{C}}\oplus\mathfrak{z}$, where
$\mathfrak{z}$ has basis $Z^{IJ}$ and $\bar Z_{IJ}$ for $1\le I<J\le\mathcal{N}$ (put $Z^{JI}=-Z^{IJ}$, $\bar Z_{JI}=-\bar Z_{IJ}$ and $Z^{II}=\bar Z_{II}=0$), and odd part
$\mathfrak{s}_{\bar1}=\bigoplus_{I=1}^{\mathcal{N}}(S^I\oplus\bar S_I)$, where $S^I$ has basis $Q^I_1,Q^I_2$ and $\bar S_I$ has basis $\bar Q_{I\dot1},\bar Q_{I\dot2}$. The
super-bracket is as follows.

1. On $\mathfrak{p}_{\mathbb{C}}$ it is the Lie bracket of $\mathfrak{p}_{\mathbb{C}}$, and every element of $\mathfrak{z}$ has zero bracket with all of $\mathfrak{s}_{\mathcal{N}}$.
2. Translations act trivially on the odd part: $[P_\mu,Q^I_\alpha]=[P_\mu,\bar Q_{I\dot\beta}]=0$.
3. The Lorentz algebra acts on each $S^I$ as on $S$ and on each $\bar S_I$ as on $\bar S$.
4. The odd–odd brackets are symmetric and given by

    $$
    \{Q^I_\alpha,\bar Q_{J\dot\beta}\}=2\,\delta^I_J\,\sigma^\mu_{\alpha\dot\beta}P_\mu,\qquad
    \{Q^I_\alpha,Q^J_\beta\}=\varepsilon_{\alpha\beta}Z^{IJ},\qquad
    \{\bar Q_{I\dot\alpha},\bar Q_{J\dot\beta}\}=\varepsilon_{\dot\alpha\dot\beta}\bar Z_{IJ}.
    $$

With these brackets the super-Jacobi identity holds. For $\mathcal{N}=1$ there are no central charges and $\mathfrak{s}_1$ is the $\mathcal{N}=1$ super-Poincaré algebra.
The real form relevant to unitary representations has $(Q^I_\alpha)^*=\bar Q_{I\dot\alpha}$, $(Z^{IJ})^*=\bar Z_{IJ}$ and the real Poincaré generators.

## Depends on

- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md)
- [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md)

## Proof depends on

- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md), for the equivariance of the brackets with $P_\mu$

## Expansion

A good expansion starts by checking the definition against the source at the locator below: the signs and factors in the three anticommutators, the index
positions and antisymmetry of the central charges, and the convention for $\varepsilon$ on dotted indices. It then has pages for

- the super-Jacobi identity, from the invariance of $\varepsilon_{\alpha\beta}$ and $\varepsilon_{\dot\alpha\dot\beta}$ and the equivariance of $\sigma^\mu P_\mu$ under the Lorentz algebra;
- the real form with $(Q^I_\alpha)^*=\bar Q_{I\dot\alpha}$ and $(Z^{IJ})^*=\bar Z_{IJ}$.

## Sources

- A. Bilal, "Introduction to Supersymmetry", LPTENS-01/04 lecture notes ([arXiv:hep-th/0101055v1](https://arxiv.org/abs/hep-th/0101055v1)), §3.1, equations (3.1)–(3.3),
  for the extended algebra and its antisymmetric central charges (not read; unverified).
- The super-Jacobi identity for these brackets is derived here from the case $\mathcal{N}=1$ and the invariance of $\varepsilon$.
