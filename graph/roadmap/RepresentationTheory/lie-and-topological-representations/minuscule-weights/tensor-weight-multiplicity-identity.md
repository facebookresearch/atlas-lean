# Weight-multiplicity identity for a tensor product

**Lemma (Lecouvey–Lesigne–Peigné, Lemma 2.2.1).** Fix a Cartan subalgebra $\mathfrak h$ and positive roots for a finite-dimensional simple complex Lie algebra. Let $P$ be its integral weight lattice and $P_+$ the set of dominant weights in $P$. For $\eta\in P_+$ let $V_\eta$ be the finite-dimensional irreducible module of highest weight $\eta$. For $\xi\in P$ define $K_{\eta,\xi}=\dim(V_\eta)_\xi$, where $(V_\eta)_\xi$ consists of the vectors $v\in V_\eta$ satisfying $hv=\xi(h)v$ for every $h\in\mathfrak h$.

For $\lambda,\omega,\nu\in P_+$, write $m_{\lambda,\omega}^{\nu}$ for the multiplicity of $V_\nu$ in $V_\lambda\otimes V_\omega$. Then for every $\beta\in P$,

$$
\sum_{\nu\in P_+}m_{\lambda,\omega}^{\nu}K_{\nu,\beta}
=\sum_{\gamma\in P}K_{\lambda,\gamma}K_{\omega,\beta-\gamma}.
$$

The left side counts the dimensions of the $\beta$-weight spaces across the irreducible summands. The right side counts pairs of weights of the factors that add to $\beta$, with each pair weighted by the product of its two multiplicities.

## Depends on

- [Tensor-product multiplicities for highest-weight modules](highest-weight-tensor-multiplicity.md)

## Sources

- C. Lecouvey, E. Lesigne and M. Peigné, [*Random Walks in Weyl Chambers and Crystals*](https://arxiv.org/pdf/1010.2341v2), §2.2, pp. 5–6 for weight spaces and their dimensions, and Lemma 2.2.1 and its proof, pp. 6–7, for the identity.
