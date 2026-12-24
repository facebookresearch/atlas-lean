# Uniqueness on the conjugate diagonal

Let $V\subseteq\mathbb C^n\times\mathbb C^n$ be a connected open set meeting $D=\{(z,\bar z):z\in\mathbb C^n\}$. If two holomorphic functions on $V$ agree on $D\cap V$, then they agree throughout $V$. The hypothesis gives agreement on the conjugate diagonal inside $V$, not on an open subset of the complex product.

## Depends on

- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Bar Deriv Along](../../../../../Analysis/complex-analysis/several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md) and [Chain rule for Jacobian matrices](../../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule to the real-coordinate map $z\mapsto(z,\bar z)$ and take Wirtinger derivatives in each coordinate direction.
- [Analytic At of differentiable On of mem nhds](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md) and [Eventually Eq zero of taylor Coeff eq zero](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/eventually-eq-zero-of-taylor-coeff-eq-ze.md): translate a diagonal point to zero and use vanishing of all Taylor coefficients of the holomorphic difference.
- [Identity theorem for holomorphic maps](../identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): propagate local equality through the connected domain.

## Expansion

Attach the chain-rule identities on the conjugate diagonal and their iteration over all mixed derivatives in Lemma 3.1.4, pp. 106–107.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §3.1, Lemma 3.1.4 and proof, pp. 106–107.
