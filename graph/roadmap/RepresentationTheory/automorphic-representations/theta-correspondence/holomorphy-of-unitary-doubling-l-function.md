# Holomorphy of the unitary doubling L-function at the Rallis point

**Theorem (Gan–Qiu–Takeda, Theorem 11.4(ii), unitary case).** Let $F$ be a number field with adele ring $\mathbb A_F$, let $E/F$ be quadratic, and let $U$ be a nondegenerate skew-Hermitian space of dimension $n\ge 1$ over $E$. Let $\pi$ be an irreducible cuspidal automorphic representation of $\mathrm U(U)(\mathbb A_F)$, with local components $\pi_v$ at the places $v$ of $F$. Let $V$ be a nondegenerate Hermitian space over $E$ of dimension $m$ and Witt index $r$, with $n<m\le 2n$ and $r\le n$. Fix a nontrivial additive character $\psi$ of $F\backslash\mathbb A_F$ and splitting data for the theta correspondence. Write $\chi_V$ for the splitting character attached to $V$ on the $\mathrm U(U)$ side and $\chi_{V,v}$ for its local component.

Use the standard doubling Euler product $L(t,\pi\times\chi_V)=\prod_v L(t,\pi_v\times\chi_{V,v})$ of Gan–Qiu–Takeda, §11.6. Its local factors are the standard factors of Lapid–Rallis and Yamana for the family of doubling integrals

$$
\int_{\mathrm U(U)(F_v)}\Phi_{v,s}(g,1)\,\overline{\langle\pi_v(g)f_{1,v},f_{2,v}\rangle}\,dg.
$$

Here $\Phi_{v,s}$ is a section of the normalized Siegel induction with character $\chi_{V,v}$ and parameter $s$ on the unitary group of $U\oplus U^-$ over $F_v$, where $U^-$ has the negative of the form on $U$. The element $(g,1)$ acts as $g$ on the first summand and as the identity on the second. The vectors $f_{1,v},f_{2,v}$ lie in $\pi_v$, the invariant Hermitian pairing is linear in its first variable and conjugate-linear in its second, and $dg$ is a local Haar measure. Thus the coefficient used in the integral is the complex conjugate of the ordinary matrix coefficient.

Suppose the global theta lift of $\pi$ vanishes to each space in the Witt tower of $V$ with Witt index less than $r$. Suppose also that the local theta lift of $\pi_v$ to the isometry group of $V_v=V\otimes_F F_v$ is nonzero at every place $v$, with the localized splitting data. Then $L(s+\tfrac12,\pi\times\chi_V)$ is holomorphic at $s_{m,n}=(m-n)/2$.

**Proof.** If the $L$-function had a pole there, Yamana’s pole theorem and persistence up the global Witt tower would give a Hermitian space $V^\#$ of dimension $2n-m$ with the same splitting character and a nonzero global theta lift of $\pi$ to its isometry group. Since $2n-m<m$, a space of this dimension in the tower of $V$ would have Witt index strictly less than $r$: each step up the tower adds a hyperbolic plane. The lower-lift vanishing therefore excludes the tower of $V$ (Gan–Qiu–Takeda, proof of Theorem 11.4(ii)).

By the local–global principle for Hermitian spaces, the two towers differ at some place $v$: otherwise, after adding hyperbolic planes to $V^\#$ to reach dimension $m$, the two spaces would be isometric at every place and hence globally. Such a place is non-split. Indeed, over $E\otimes_F F_v\cong F_v\times F_v$ the involution exchanges the two factors. A nondegenerate Hermitian form then pairs the two summands perfectly, so its isometry class is determined by dimension. Adding hyperbolic planes to equalize the dimensions $m$ and $2n-m$, which have the same parity, would therefore put $V_v$ and $V^\#_v=V^\#\otimes_F F_v$ in the same local Witt tower at a split place.

The nonzero global lift to $V^\#$ gives a nonzero local lift to $V^\#_v$ at the place where the towers differ, while the lift to $V_v$ is nonzero by hypothesis. With the same localized characters, conservation bounds the sum of the two first-occurrence dimensions below by $2n+2$. The dimensions of $V_v$ and $V^\#_v$ are at least their respective first-occurrence dimensions, yet their sum is $m+(2n-m)=2n$. This contradiction rules out the pole (Gan–Qiu–Takeda, proof of Theorem 11.4(ii); Sun–Zhu, Theorem 1.10 at a finite place and Theorem 7.6, inequality (85), at a real non-split place).

## Depends on

- [Global theta lifts of cusp forms](global-theta-lifts.md), for the global lifts in a Witt tower
- [Splitting characters and the Weil representation of unitary dual pairs](weil-representation-of-unitary-dual-pairs.md), for the character and splitting conventions
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the local components of $\pi$
- [Siegel Eisenstein series on unitary groups](siegel-eisenstein-series-on-unitary-groups.md), for the normalized Siegel induction on the doubled group

## Proof depends on

- [Poles of L-functions and nonvanishing of global theta lifts](poles-of-doubling-l-functions-and-nonvanishing-of-theta-lifts.md), for the pole theorem used to obtain the complementary lift
- [Constant terms of theta lifts for unitary groups](constant-terms-of-theta-lifts.md), for persistence up the global Witt tower
- [Local–global principle for Hermitian spaces over a quadratic extension](../../../NumberTheory/quadratic-forms-sums-of-squares/hermitian-local-global-principle.md), for finding a place where the towers differ
- [Conservation relations for the local theta correspondence](conservation-relations-for-local-theta-correspondence.md), for the lower bound on the sum of first-occurrence dimensions

## Sources

- W. T. Gan, Y. Qiu and S. Takeda, “The regularized Siegel-Weil formula (the second term identity) and the Rallis inner product formula,” Invent. Math. 198 (2014), 739–831, [arXiv:1207.4709v3](https://arxiv.org/abs/1207.4709v3), §2.1 for the additive character, §2.2 for Witt towers, §11.4 for the second-term and convergent ranges, §§11.5–11.6 for the Siegel section and local doubling convention, and Theorem 11.4(ii) and its proof, preprint pp. 54–55, for the holomorphy assertion and pole argument.
- B. Sun and C.-B. Zhu, “Conservation relations for local theta correspondence,” [arXiv:1204.2969v3](https://arxiv.org/abs/1204.2969v3), §1.5, equation (8) and Theorem 1.10, and §7, Theorem 7.6, inequality (85).
