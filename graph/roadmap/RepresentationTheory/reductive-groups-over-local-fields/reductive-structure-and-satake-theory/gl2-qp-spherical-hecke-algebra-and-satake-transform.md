# Explicit spherical Hecke algebra and Satake transform for GL₂(ℚ_p)

For $G = \mathrm{GL}_2(\mathbb{Q}_p)$ and $K = \mathrm{GL}_2(\mathbb{Z}_p)$, the Satake transform maps the spherical Hecke operators $T_p = \mathbf{1}_{K\mathrm{diag}(p,1)K}$ and $S_p = \mathbf{1}_{K\mathrm{diag}(p,p)K}$ to $p^{1/2}(x_1 + x_2)$ and $x_1 x_2$ in $\mathbb{C}[x_1^{\pm 1}, x_2^{\pm 1}]^{S_2}$.

Let $p$ be a prime, $G = \mathrm{GL}_2(\mathbb{Q}_p)$, $K = \mathrm{GL}_2(\mathbb{Z}_p)$, and $B = TN$ the upper-triangular Borel subgroup with diagonal torus $T(\mathbb{Q}_p)$ and upper-unipotent subgroup $N(\mathbb{Q}_p)$ consisting of matrices $n(u) = \begin{pmatrix} 1 & u \\ 0 & 1 \end{pmatrix}$ ($u \in \mathbb{Q}_p$). Normalize Haar measures so that $\mathrm{vol}(K) = 1$, $\mathrm{vol}(T(\mathbb{Z}_p)) = 1$, and $\mathrm{vol}(N(\mathbb{Z}_p)) = \mathrm{vol}(\mathbb{Z}_p) = 1$. The modulus character is $\delta_B(\mathrm{diag}(t_1, t_2)) = \lvert t_1 / t_2 \rvert_p$.

Define the two spherical Hecke operators in $\mathcal{H}(G, K)$:

$$T_p = \mathbf{1}_{K \mathrm{diag}(p, 1) K}, \qquad S_p = \mathbf{1}_{K \mathrm{diag}(p, p) K}.$$

Identify $\mathcal{H}(T, T \cap K) \cong \mathbb{C}[x_1^{\pm 1}, x_2^{\pm 1}]$ by sending $\mathbf{1}_{\mathrm{diag}(p^{k_1}, p^{k_2}) T(\mathbb{Z}_p)}$ to $x_1^{k_1} x_2^{k_2}$ ($k_1, k_2 \in \mathbb{Z}$), with the Weyl group $S_2$ swapping $x_1$ and $x_2$.

**Theorem (Explicit Satake transform for $\mathrm{GL}_2(\mathbb{Q}_p)$).**

1. **Evaluation of $\mathcal{S}(T_p)$.** For $t = \mathrm{diag}(p^{k_1}, p^{k_2})$ and $n(u) = \begin{pmatrix} 1 & u \\ 0 & 1 \end{pmatrix}$, the matrix $tn(u)$ has diagonal $(p^{k_1}, p^{k_2})$ and top-right entry $p^{k_1} u$; it belongs to $K \mathrm{diag}(p, 1) K$ if and only if $k_1, k_2 \ge 0$, $k_1 + k_2 = 1$, and $p^{k_1} u \in \mathbb{Z}_p$. The only two solutions are $(k_1, k_2) = (1, 0)$ (where $u \in p^{-1}\mathbb{Z}_p$ has measure $p$ and $\delta_B(\mathrm{diag}(p, 1))^{1/2} = |p|_p^{1/2} = p^{-1/2}$, giving $p^{-1/2} \cdot p = p^{1/2}$) and $(k_1, k_2) = (0, 1)$ (where $u \in \mathbb{Z}_p$ has measure $1$ and $\delta_B(\mathrm{diag}(1, p))^{1/2} = |p^{-1}|_p^{1/2} = p^{1/2}$, giving $p^{1/2} \cdot 1 = p^{1/2}$). Therefore

    $$\mathcal{S}(T_p) = p^{1/2}(x_1 + x_2) \in \mathbb{C}[x_1^{\pm 1}, x_2^{\pm 1}]^{S_2}.$$

2. **Evaluation of $\mathcal{S}(S_p)$.** Since $tn(u) \in pK$ if and only if $k_1 = k_2 = 1$ and $u \in \mathbb{Z}_p$ (measure $1$), and $\delta_B(\mathrm{diag}(p, p))^{1/2} = 1$,

    $$\mathcal{S}(S_p) = x_1 x_2, \qquad \mathcal{S}(S_p^{-1}) = (x_1 x_2)^{-1}.$$

3. **Algebra generators and convolution identity.** Because the elementary symmetric polynomials $e_1 = x_1 + x_2$ and $e_2^{\pm 1} = (x_1 x_2)^{\pm 1}$ generate $\mathbb{C}[x_1^{\pm 1}, x_2^{\pm 1}]^{S_2}$, the Satake isomorphism gives

    $$\mathcal{H}\bigl(\mathrm{GL}_2(\mathbb{Q}_p), \mathrm{GL}_2(\mathbb{Z}_p)\bigr) = \mathbb{C}[T_p, S_p, S_p^{-1}].$$

    In particular, writing $T_{p^2}^{\mathrm{prim}} = \mathbf{1}_{K \mathrm{diag}(p^2, 1) K}$, direct left-coset counting and the Satake transform both yield

    $$T_p * T_p = T_{p^2}^{\mathrm{prim}} + (p + 1)\,S_p, \qquad \mathcal{S}(T_{p^2}^{\mathrm{prim}}) = p(x_1^2 + x_2^2) + (p - 1)\,x_1 x_2.$$

Sign and measure check: the choice $p^{1/2} > 0$ fixes the positive real square root; changing $\mathrm{vol}(N(\mathbb{Z}_p))$ scales $\mathcal{S}$ by a constant and would fail to preserve $\mathcal{S}(e_K) = 1$.

## Depends on

- [Double coset decomposition of K diag(p, 1) K in GL₂(ℚ_p)](gl2-qp-double-coset-decomposition.md), for the double cosets $K \mathrm{diag}(p, 1) K$ and $K \mathrm{diag}(p, p) K$ and their left $K$-coset decompositions
- [Unramified Satake parameters and local Langlands L-factors for split reductive groups](unramified-satake-isomorphism-and-parameters.md), for the Satake transform $\mathcal{S}$ and its isomorphism onto $\mathbb{C}[X_*(T)]^W$
- [Spherical Hecke algebra and convolution structure](spherical-hecke-algebra-and-convolution.md), for the convolution product and unit $e_K = \mathbf{1}_K$

## Proof depends on

- [Double coset decomposition of K diag(p, 1) K in GL₂(ℚ_p)](gl2-qp-double-coset-decomposition.md), for the membership criterion $M_2(\mathbb{Z}_p)$ with $v_p(\det) = 1$ and the $p+1$ left $K$-coset representatives
- [Unramified Satake parameters and local Langlands L-factors for split reductive groups](unramified-satake-isomorphism-and-parameters.md), for the definition of $\mathcal{S}$ and bijectivity onto $\mathbb{C}[x_1^{\pm 1}, x_2^{\pm 1}]^{S_2}$
- [Iwasawa decomposition and Haar integration for p-adic reductive groups](p-adic-iwasawa-decomposition.md), for the modulus character $\delta_B(\mathrm{diag}(t_1, t_2)) = \lvert t_1/t_2 \rvert_p$

## Sources

- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §4.6 (Spherical representations, Hecke algebra and Satake isomorphism for $\mathrm{GL}_2$) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
- B. H. Gross, "On the Satake isomorphism", LMS Lecture Note Ser. 254, Cambridge University Press, 1998, §4, pp. 228–231 ([DOI](https://doi.org/10.1017/CBO9780511662010.006)).
- P. Cartier, "Representations of p-adic groups: a survey", Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, §4.2, Example 4.3 ([AMS](https://www.ams.org/books/pspum/033.1/)).
