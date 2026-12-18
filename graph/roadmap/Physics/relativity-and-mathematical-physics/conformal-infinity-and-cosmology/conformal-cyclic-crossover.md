# Crossover surface in conformal cyclic cosmology

**Definition.** In Penrose's conformal cyclic cosmology, a crossover surface is a spacelike hypersurface $X$ of a Lorentzian manifold $(N, g)$ at which a past aeon $\hat g = \Pi^{-2} g$, solving the Einstein equations with $\Lambda > 0$ and having $X$ as its future conformal boundary, meets a future aeon $\check g = \Pi^2 g$. The datum includes a smooth bridging metric $g$ and a defining function $\Pi$ on both sides of $X$. The past-side prescription for $\Pi$ is not an evolution law for the future metric.

**Definition.** A CCC crossover datum is a tuple $(N, g, X, \Pi)$, with the bridging metric $g$ and defining function $\Pi$ both given on all of $N$, such that:

1. $(N, g)$ is a smooth time-oriented Lorentzian four-manifold;
2. $X \subset N$ is a connected embedded spacelike hypersurface that separates $N$ into a past part $N^{-}$ and a future part $N^{+}$;
3. $\Pi : N \to \mathbb{R}$ is smooth, $\Pi > 0$ on $N^{-}$, $\Pi < 0$ on $N^{+}$, $\Pi^{-1}(0) = X$, and $d\Pi \neq 0$ on $X$;
4. the past aeon $(N^{-}, \hat g)$, $\hat g = \Pi^{-2} g$, solves the Einstein equations with cosmological constant $\Lambda > 0$ and a stress-energy tensor that is trace-free near $X$, and $X$ is its future conformal boundary;
5. the model specifies a prescription for the past conformal factor. The restriction of $\Pi$ to $N^{-}$ must satisfy that prescription for $\hat g$ (with any remaining constant normalization specified separately). This is a condition on the supplied data, not a claim that a prescription always has a unique solution.

Given the datum, the future metric is $\check g=\Pi^2g$ on $N^{+}$. The past metric and the prescription alone do not determine it. For example, fix $\Pi$ and replace $g$ by $e^{2f}g$, where $f$ is smooth, nonzero and compactly supported in the interior of $N^{+}$. This preserves the past metric, the defining conditions and every derivative at $X$, but changes $\check g$ on the support of $f$. No independent field equation for $\check g$ is imposed here.

The functions $\hat\Omega = \Pi^{-1}$ and $\check\omega = -\Pi$ are both defined on all of $N \setminus X$, where $\hat\Omega\, \check\omega = -1$; the past aeon uses $\hat g = \hat\Omega^2 g$ on $N^{-}$ and the future aeon $\check g = \check\omega^2 g$ on $N^{+}$. This relation between the two conformal factors, each extended off its own aeon through $\Pi$, is the form of Penrose's reciprocal hypothesis used by Tod; on $X$ itself $\hat\Omega$ is undefined and $\check\omega = 0$.

## Depends on


- [Spacelike immersions](../black-holes-and-singularities/is-spacelike-immersion.md)
- [Trace-free stress-energy](trace-free-stress-energy.md)
- [Einstein equation with a trace-free source and positive cosmological constant](einstein-equation-trace-free-source.md)

## Proof depends on

None.

## Expansion

- **Local future-side comparison.** Since $X$ is connected and spacelike and $d\Pi$ is nonzero on $X$, for $b>0$ one can take a connected neighbourhood $U\subset\{|\Pi|<b\}$ of $X$ on which $d\Pi$ is timelike. The past and future signs of $\Pi$ orient $T=-\Pi$ so that it increases along future-directed causal curves in $(U,g)$. The region $U\cap\{0<T<b\}$ with $\check g=T^2g$ then meets the [isotropic cosmological singularity](isotropic-cosmological-singularity.md) definition, with regular spacetime $(U,g)$ and $\Omega(T)=T$. This is a local argument, not a statement that $T$ extends as a cosmic time function beyond $U$.
- **Past conformal boundary.** The datum supplies $g=\Pi^2\hat g$ on the past side and a spacelike zero set of $\Pi$. The [smooth Starobinsky boundary calculation](starobinsky-spacelike-boundary.md) gives an explicit spacelike future boundary in the positive-$\Lambda$ setting of Tod's Eq. (5). The general Penrose conformal-boundary definition and the hypotheses under which the Einstein equations with $\Lambda>0$ force a smooth conformal boundary to be spacelike are not covered by that calculation. Finite-parameter arrival of physical geodesics is not part of the boundary definition.
- **Field equation and matter.** The dependencies give the pointwise trace condition and Tod's equation on a region with trace-free stress-energy. The sourced Einstein equation without that restriction and the conformal rescaling and conservation laws for specific matter models remain separate; the pointwise trace condition alone is not a conformal matter evolution law.
- **Reciprocity and choice of factor.** Tod's Eqs. (1)–(3) supply the bridging and reciprocal relations already in the datum. The [leading-coefficient prescription](tod-leading-crossover-coefficients.md) records both the vanishing second coefficient from delayed rest mass and the choice of the first by Yamabe minimization on a compact boundary. It does not cover the noncompact case, the constant bridging scalar-curvature equation (13) and Tod's choice $s=-s_I$ with $s_I$ the scalar curvature of the boundary metric, the determination of the third and higher coefficients beginning with Eq. (14), or the residual normalization in Eq. (15). The formal continuation of the past metric and factor expansions used in Section 7 is also distinct from the choice of the first two coefficients.
- **Post-bang matter and scope.** Sections 5–7 calculate effective matter from the rescaled metric. The leading radiation term and the next-order trace-free spatial correction governed by the trace-free boundary Ricci tensor each remain to be represented. These orders in post-bang time do not establish existence or uniqueness of a smooth continuation throughout $N^+$. Conformal cyclic cosmology is a proposed physical model, not an observational consequence of the crossover definition.

## Sources

- K. P. Tod, "The equations of Conformal Cyclic Cosmology", General Relativity and Gravitation 47 (2015), 17; arXiv:1309.7248v2, Section 1, eqs. (1)–(3) (bridging metric and reciprocal hypothesis), Section 4, eqs. (12)–(15) (the formal expansion of $\phi$ and the prescription), and Sections 5–7 (the post-bang matter content to the first two orders). https://doi.org/10.1007/s10714-015-1859-7
- S. W. Goode and J. Wainwright, "Isotropic singularities in cosmological models", Classical and Quantum Gravity 2 (1985), 99–115. https://doi.org/10.1088/0264-9381/2/1/010
