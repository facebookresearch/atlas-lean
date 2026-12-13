# Removal of singularities for $J$-holomorphic curves

Any $J$-holomorphic map from a punctured disk into a symplectic manifold with precompact image and finite Dirichlet energy extends uniquely to a smooth $J$-holomorphic map across the puncture.

Let $D^2 = \{z \in \mathbb C : |z| < 1\}$ be the open unit disk, let $(M, \omega)$ be a symplectic manifold with smooth $\omega$-tame almost complex structure $J$, and let $u : D^2 \setminus \{0\} \to M$ be a smooth $J$-holomorphic map such that:

1. the image $u(D^2 \setminus \{0\})$ has compact closure in $M$ (automatic when $M$ is closed);

2. the Dirichlet energy is finite:

    $$
    E(u) = \frac{1}{2}\int_{D^2 \setminus \{0\}} |du|_J^2\,ds\,dt < \infty.
    $$

Then $u$ extends uniquely to a smooth ($C^\infty$) $J$-holomorphic map $\tilde u : D^2 \to M$ agreeing with $u$ on $D^2 \setminus \{0\}$.

Without the finite-energy hypothesis, essential singularities such as $z \mapsto e^{1/z}$ on $\mathbb C P^1$ cannot be removed; without precompactness, the inclusion $u(z) = z$ into $M = \mathbb C \setminus \{0\}$ has finite energy $E(u) = \pi$ yet admits no extension across $0$ inside $M$. The proof combines the mean-value inequality on shrinking annuli (yielding $|du(z)| = o(|z|^{-1})$), the isoperimetric / monotonicity inequality (yielding continuous extension across $0$), and elliptic bootstrapping in a chart around $\tilde u(0)$ to upgrade continuity to $C^\infty$.

## Depends on

- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)
- [Mean-value inequality for $J$-holomorphic curves](mean-value-inequality-for-j-holomorphic-curves.md)
- [Monotonicity lemma for $J$-holomorphic curves](monotonicity-lemma-for-j-holomorphic-curves.md)

## Proof depends on

- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)
- [Mean-value inequality for $J$-holomorphic curves](mean-value-inequality-for-j-holomorphic-curves.md)
- [Monotonicity lemma for $J$-holomorphic curves](monotonicity-lemma-for-j-holomorphic-curves.md)

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Theorem 4.1.2 and §4.5 (Removal of singularities).
- J. Sacks and K. Uhlenbeck, *The existence of minimal immersions of $2$-spheres*, Ann. of Math. 113 (1981), 1–24, Theorem 3.6, [doi:10.2307/1971131](https://doi.org/10.2307/1971131).
- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §1.4–1.5 (Removal of singularities).
