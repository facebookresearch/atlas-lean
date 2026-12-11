# A Boolean presentation by primitive recursive slices

Fix a super pr-sparse set $A\subseteq\mathbb N$ and a standard effective list $(X_e)_{e\in\mathbb N}$ of the primitive recursive sets. Index $e$ denotes the slice $A\cap X_e$. Join and meet are computed on indices by taking union and intersection of the cuts $X_e$; complement is computed by replacing the cut $X_e$ with $\mathbb N\setminus X_e$. The equality relation of the presentation is

$$
i\approx j\quad\Longleftrightarrow\quad (A\cap X_i)\mathbin{\triangle}(A\cap X_j)\text{ is primitive recursive},
$$

where $\triangle$ denotes symmetric difference. This is a $\Sigma^0_2$ relation: some $X_k$ has, on every input, the characteristic function of that symmetric difference. The zero class consists of the primitive recursive slices; the top is the class of $A$.

## Depends on

- [Super pr-sparse sets](super-pr-sparseness.md)
- [Arithmetical presentations of Boolean algebras](boolean-presentation.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Notation 3.4(1)–(2) and the displayed formula following it.
