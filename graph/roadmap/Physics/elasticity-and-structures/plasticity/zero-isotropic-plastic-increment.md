# When the isotropic plastic strain increment vanishes

Let $D$ be the space of real symmetric trace-free $3\times 3$ matrices with the Frobenius
inner product. Let $K\subseteq D$ be a fixed, pressure-independent, nonempty closed convex
yield set. For a trial deviator $\sigma_{\mathrm{tr}}\in D$ and shear modulus $\mu>0$,
let $\sigma=P_K(\sigma_{\mathrm{tr}})$ be the unique point of $K$ nearest to the trial deviator
in the Frobenius norm and set

$$
\Delta\varepsilon_p=\frac{\sigma_{\mathrm{tr}}-\sigma}{2\mu}.
$$

The increment satisfies

$$
\Delta\varepsilon_p=0\quad\Longleftrightarrow\quad\sigma_{\mathrm{tr}}\in K.
$$

## Depends on

- [Deviatoric stresses](deviatoric-return-map-in-the-frobenius-metric/deviatoric-stresses.md)
- [Plastic strain increment](deviatoric-return-map-in-the-frobenius-metric/plastic-strain-increment.md)
- [Nearest-point projection onto a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

- [Finite-dimensional subspaces are complete](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [The convex projection lies in the set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-mem.md)
- [The convex projection fixes the points of the set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-self-of-mem.md)

## Expansion

The equivalence is derived here. Check the converse using $\mu>0$ and membership of
the projection in $K$. Verify the Frobenius projection rule and the factor $2\mu$ in
the isotropic correction against the computational plasticity reference.

## Sources

- [Return mapping](README.md#sources) for the constitutive convention to be checked.
