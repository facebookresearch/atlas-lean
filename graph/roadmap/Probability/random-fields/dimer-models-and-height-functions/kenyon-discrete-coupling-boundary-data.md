# Discrete analyticity and boundary data of Kenyon’s coupling function

Let $M$ be the interior dual of a [Temperleyan polyomino](kenyon-temperleyan-polyomino-and-approximation.md) of mesh $\varepsilon$ with a domino tiling. Use the [signed Kasteleyn weights](kenyon-square-grid-kasteleyn-laplacian.md) and write $C(v,w)$ for the inverse entry with white source $v$ and black target $w$, so that $D C(v,\cdot)=\delta_v$. In the symmetric inverse on both colors the same-color entries are zero. As a function of the target, $C(v,\cdot)$ satisfies the discrete Cauchy–Riemann equation $D C(v,\cdot)=0$ at white sites other than $v$. For $v\in W_j$ it is real on $B_j$ and purely imaginary on $B_{1-j}$.

Let $Y$ consist of the sites of $B_0$ outside $M$ adjacent to white sites of $M$. Form the graph $B_0'(P)$ from $B_0\cap M$ together with $Y$, joining two sites at axial distance $2\varepsilon$ when the intervening white site lies in $M$. Write $V$ for the added exposed sites on the inner boundaries. If $v\in W_0$ and $v\pm\varepsilon$ are in $(B_0\cap M)\setminus V$, extend $\operatorname{Re}C(v,\cdot)$ by zero to $Y$. Its positive graph Laplacian on $(B_0\cap M)\setminus V$ is $\delta_{v+\varepsilon}-\delta_{v-\varepsilon}$. If $v\in W_1$ and $v\pm i\varepsilon$ lie in the same set, the zero extension of $\operatorname{Im}C(v,\cdot)$ has Laplacian $-\delta_{v+i\varepsilon}+\delta_{v-i\varepsilon}$ there. In each case this real-valued component has a single-valued discrete harmonic conjugate away from the sources; the conjugate is specified by the corresponding discrete Cauchy–Riemann equations.

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)
- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)

## Proof depends on

- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)

## Expansion

State the discrete Cauchy–Riemann equations on the finite dual, their boundary extensions on the two black sublattices, and the corresponding single-valued conjugacy statement with the two-site source.

- Prove that with the signed weights a pair of real functions $f$ on the white-adjacent black class $B_0$ and $g$ on $B_1$ satisfies the discrete Cauchy–Riemann equations exactly when $K(f + ig) = 0$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, §3.3, p. 8).
- Prove that $C$ is symmetric, that $C(v, w) = 0$ when $v$ and $w$ have the same colour, and that for a white source $v$ the function $C(v, \cdot)$ is discrete analytic in the target with a pole at $v$ (Kenyon, 1999, arXiv:math-ph/9910002v1, Lemma 8 and its proof, p. 10).
- Prove that for $v \in W_0$ the function $C(v, \cdot)$ satisfies $\Delta C(v, \cdot) = K^* K C(v, \cdot) = K^* \delta_v$ at every site of $B_0 \cap M$ other than the exposed sites (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Lemma 9, p. 11).
- Prove that $\operatorname{Re} C(v, \cdot)$, extended by zero to $Y$, is harmonic on $(B_0 \cap M) \setminus (V \cup \{v \pm \varepsilon\})$ with Laplacian $\pm 1$ at $v \pm \varepsilon$, and that $\operatorname{Im} C(v, \cdot)$ is its single-valued harmonic conjugate (Kenyon, 1999, arXiv:math-ph/9910002v1, Lemma 9 and its proof, pp. 10–11).

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §3.1, Eqs. (1)–(2), §4, Lemma 8, and §4.1, Lemma 9 and Fig. 5, pp. 7–8 and 10–11; §5.3 for the mesh convention.
- arXiv:math-ph/9910002v1 (1999), read; published as R. Kenyon, *Annals of Probability* 28(2):759–795, 2000. The step locators follow this version.
