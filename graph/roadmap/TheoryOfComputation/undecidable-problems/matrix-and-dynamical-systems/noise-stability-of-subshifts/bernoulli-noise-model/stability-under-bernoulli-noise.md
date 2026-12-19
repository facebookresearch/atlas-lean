# Besicovitch stability under Bernoulli noise

Let $F$ be a finite family of forbidden patterns on $\mathbb Z^d$ over a finite alphabet. Its subshift $X_F$ is stable if it is nonempty and there is a nondecreasing $f:[0,1]\to[0,\infty)$, continuous at $0$ and satisfying $f(0)=0$, such that

$$
\sup_{\mu\in\mathcal M_F^{\mathcal B}(\epsilon)}d_B(\mu,\mathcal M_F)\leq f(\epsilon)\qquad(0\leq\epsilon\leq1).
$$

Here $\mathcal M_F$ consists of the translation-invariant clean laws. The supremum runs over symbol marginals of admissible invariant noisy laws with Bernoulli obscuration parameter **at most** $\epsilon$. The target $P_{\rm stab}$ of the decision problem consists of the finite presentations with this property; the dimension, finite alphabet, windows and forbidden symbol tables are encoded as finite data.

## Depends on

- [Invariant measures with Bernoulli noise](bernoulli-noisy-measures.md)
- [Besicovitch distance between invariant measures](besicovitch-distance-of-measures.md)

## Proof depends on

None.

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Definition 2.5 and §2.2.
