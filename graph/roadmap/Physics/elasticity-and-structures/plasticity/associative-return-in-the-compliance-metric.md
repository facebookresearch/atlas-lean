# Associative return in the compliance metric

Let $D$ be the space of real symmetric trace-free $3\times 3$ matrices with Frobenius inner
product $\langle\cdot,\cdot\rangle_F$. Let $K\subseteq D$ be a fixed, pressure-independent,
nonempty closed convex yield set. Let $C\colon D\to D$ be linear, self-adjoint and positive
definite for the Frobenius inner product.

For a trial deviator $\sigma_{\mathrm{tr}}\in D$, an associative return consists of a stress
$\sigma\in K$ and a plastic strain increment $\Delta\varepsilon_p\in D$ satisfying

$$
C\Delta\varepsilon_p=\sigma_{\mathrm{tr}}-\sigma,
\qquad
\langle\Delta\varepsilon_p,\tau-\sigma\rangle_F\le 0
\quad\text{for every }\tau\in K.
$$

There is exactly one such pair. With $P_K^{C^{-1}}$ denoting nearest-point projection onto
$K$ in the compliance inner product $\langle a,b\rangle_{C^{-1}}=\langle a,C^{-1}b\rangle_F$
for $a,b\in D$, the pair is

$$
\sigma=P_K^{C^{-1}}(\sigma_{\mathrm{tr}}),
\qquad
\Delta\varepsilon_p=C^{-1}(\sigma_{\mathrm{tr}}-\sigma).
$$

## Depends on

- [Deviatoric stresses](deviatoric-return-map-in-the-frobenius-metric/deviatoric-stresses.md)
- [Compliance inner product on deviatoric stresses](deviatoric-compliance-inner-product.md)
- [Nearest-point projection onto a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

- [Finite-dimensional subspaces are complete](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Existence and uniqueness of the nearest point](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md)
- [Nearest-point criterion on a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/nearest-point-criterion-on-a-convex-set.md)

## Expansion

The projection characterization is derived here. Check that closedness gives completeness
in the compliance norm and that the nearest-point criterion gives both directions of the
normality condition. Verify the sign of that condition and the return formula against
the computational plasticity reference.

## Sources

- [Return mapping](README.md#sources) for the constitutive convention to be checked.
