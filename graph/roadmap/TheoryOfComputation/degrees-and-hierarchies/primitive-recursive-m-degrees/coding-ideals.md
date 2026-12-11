# Coding ideals by degrees below the sparse degree

Let $A$ be super pr-sparse via $f$, with degree $a$. For $x\leq a$, write $I_x=\{z\in B(a):z\leq x\}$, where $B(a)$ is the complemented part of the lower cone of $a$. Use the presentation sought in the comparison with primitive recursive slices of $A$: the complexity of an ideal refers to its index set in this presentation. The coding step is to represent each such $\Sigma^0_2$-ideal $I$ by some degree $c_I\leq a$ satisfying

$$
\forall z\in B(a),\qquad z\in I\ \Longleftrightarrow\ z\leq c_I.
$$

Here membership in $I$ is read on quotient classes. Lemma 4.1 asks for existence, not uniqueness. Its construction takes $C_I=g^{-1}(A)$ for a primitive recursive $g$. A breakdown should give the coding locations (Claim 4.2), the reductions placing the enumerated ideal members below $[C_I]$ (Claim 4.3), and the finite-join bound on a slice reducing to $C_I$ (Claim 4.4), all for the same presentation.

## Depends on

- [Super pr-sparse sets](super-pr-sparseness.md)
- [Complemented degrees below a degree](complemented-cone.md)
- [The lattice of arithmetical ideals of a Boolean presentation](ideal-lattice.md)
- [A Boolean presentation by primitive recursive slices](slice-presentation.md)

## Proof depends on

- [Presenting the complemented degrees by sparse slices](presenting-complemented-degrees.md)
- [Primitive recursive range test and inversion on an increasing range](range-inversion.md)

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, §4, Lemma 4.1 and its proof, Claims 4.2–4.4.
