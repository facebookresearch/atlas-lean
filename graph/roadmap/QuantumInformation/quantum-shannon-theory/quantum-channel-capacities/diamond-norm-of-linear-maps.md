# Diamond norm (completely bounded trace norm) of linear superoperators

For a linear map $\Psi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$, the diamond norm $\|\Psi\|_\diamond = \sup_{\|X\|_1 \le 1} \|(\mathrm{id}_{\mathcal{H}_A} \otimes \Psi)(X)\|_1$ stabilizes at ancilla dimension $d_A$, is multiplicative on tensor products, and gives equal-prior discrimination probability $\frac{1}{2} + \frac{1}{4}\|\Phi_1 - \Phi_2\|_\diamond$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be positive finite-dimensional complex Hilbert spaces ($d_A = \dim \mathcal{H}_A \ge 1$), and let $\Psi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a linear map. Its *diamond norm* (or *completely bounded trace norm*) is

$$
\|\Psi\|_\diamond = \sup\Bigl\{\bigl\|(\mathrm{id}_{\mathbb{C}^k} \otimes \Psi)(X)\bigr\|_1 : k \ge 1,\; X \in \mathcal{L}(\mathbb{C}^k \otimes \mathcal{H}_A),\; \|X\|_1 \le 1\Bigr\}.
$$

The supremum over $k$ can be avoided. Let $\mathcal{H}$ and $\mathcal{K}$ be finite-dimensional complex inner product spaces, possibly zero, and let $\Phi : \mathcal{L}(\mathcal{H}) \to \mathcal{L}(\mathcal{K})$ be any linear map; no positivity is assumed. Its *induced trace norm* is

$$
\|\Phi\|_{1\to1} = \max\bigl\{\|\Phi(X)\|_1 : X \in \mathcal{L}(\mathcal{H}),\; \|X\|_1 \le 1\bigr\},
$$

where the maximum exists because the unit ball is compact. Its completely bounded trace norm is $\|\Phi \otimes \mathrm{id}_{\mathcal{H}}\|_{1\to1}$, with $\mathrm{id}_{\mathcal{H}}$ the identity map on $\mathcal{L}(\mathcal{H})$ (Watrous 2018, Definitions 3.37 and 3.43). For nonzero spaces this is $\|\Phi\|_\diamond$: exchanging the two tensor factors, before and after the map, keeps trace norms, and by (1) the supremum above is attained at $k = \dim\mathcal{H}$. If $\mathcal{H}$ or $\mathcal{K}$ is zero, both norms are $0$.

**(1) Stabilization, pure-state attainment and submultiplicativity.** (Watrous 2018, Definitions 3.37, 3.43 and Theorems 3.46, 3.49, 3.51, 3.52; Kitaev–Shen–Vyalyi 2002, Section 11.2) The supremum is attained already at $k = d_A$. When $\Psi$ is Hermiticity-preserving (in particular for any difference $\Phi_1 - \Phi_2$ of quantum channels), the supremum is attained on a pure state $|\psi\rangle\langle\psi| \in \mathcal{D}(\mathcal{H}_A \otimes \mathcal{H}_A)$. Moreover, $\|\Phi\|_\diamond = 1$ for every quantum channel $\Phi$, $\|\Psi_2 \circ \Psi_1\|_\diamond \le \|\Psi_2\|_\diamond \|\Psi_1\|_\diamond$, and $\|\Psi_1 \otimes \Psi_2\|_\diamond = \|\Psi_1\|_\diamond \|\Psi_2\|_\diamond$.

**(2) Operational channel discrimination.** For two quantum channels $\Phi_1, \Phi_2 : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ chosen with equal prior probabilities $\frac{1}{2}$, the maximum single-shot discrimination probability allowing an arbitrary finite-dimensional reference system and joint measurement is

$$
p_{\mathrm{succ}}(\Phi_1, \Phi_2) = \frac{1}{2} + \frac{1}{4}\,\|\Phi_1 - \Phi_2\|_\diamond.
$$

## Proof sketch

By the singular-value decomposition of $X \in \mathcal{L}(\mathbb{C}^k \otimes \mathcal{H}_A)$ with $\|X\|_1 \le 1$ and convexity of the trace norm, the supremum is attained on rank-$1$ operators $|u\rangle\langle v|$ with unit vectors $|u\rangle, |v\rangle \in \mathbb{C}^k \otimes \mathcal{H}_A$. By the Schmidt decomposition each of the two vectors has ancilla support of dimension at most $d_A$, possibly in different subspaces of $\mathbb{C}^k$. For $k \ge d_A$ write $|u\rangle = (U \otimes I)|u'\rangle$ and $|v\rangle = (V \otimes I)|v'\rangle$ with unit vectors $|u'\rangle, |v'\rangle \in \mathbb{C}^{d_A} \otimes \mathcal{H}_A$ and a separate isometry $U, V : \mathbb{C}^{d_A} \to \mathbb{C}^k$ for each. Then

$$
(\mathrm{id}_{\mathbb{C}^k} \otimes \Psi)(|u\rangle\langle v|) = (U \otimes I)\,(\mathrm{id}_{\mathbb{C}^{d_A}} \otimes \Psi)(|u'\rangle\langle v'|)\,(V^* \otimes I),
$$

and this has the same nonzero singular values as $(\mathrm{id}_{\mathbb{C}^{d_A}} \otimes \Psi)(|u'\rangle\langle v'|)$, hence the same trace norm. For $k < d_A$ pad the ancilla, that is, embed $\mathbb{C}^k$ in $\mathbb{C}^{d_A}$. This establishes stabilization at $k = d_A$. For Hermiticity-preserving $\Psi$, the Hermitian dilation $\frac12\begin{pmatrix} 0 & X \\ X^* & 0 \end{pmatrix}$ of an $X$ with $\|X\|_1 = 1$ reduces attainment to a Hermitian operator of trace norm $1$, and by convexity to a pure state $|\psi\rangle\langle\psi|$. Applying the Holevo–Helstrom theorem to the equal-prior outputs $(\mathrm{id}_R \otimes \Phi_1)(\rho_{RA})$ and $(\mathrm{id}_R \otimes \Phi_2)(\rho_{RA})$ yields (2).

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Holevo–Helstrom theorem](../../quantum-operations/holevohelstrom-theorem.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 3.3, Definitions 3.37 and 3.43, Theorems 3.46, 3.49, 3.51 and 3.52. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- A. Yu. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, Graduate Studies in Mathematics 47, American Mathematical Society, 2002, Section 11.2. <https://doi.org/10.1090/gsm/047>
