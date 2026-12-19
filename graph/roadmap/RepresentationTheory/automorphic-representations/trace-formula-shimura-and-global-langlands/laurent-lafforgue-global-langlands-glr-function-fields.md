# Global Langlands correspondence for GLᵣ over function fields (Drinfeld, L. Lafforgue)

Over a global function field $F = \mathbb{F}_q(X)$, Laurent Lafforgue's theorem (generalizing Drinfeld for $r = 2$) gives a bijection between cuspidal automorphic representations of $\mathrm{GL}_r(\mathbb{A}_F)$ with finite-order central character and irreducible rank-$r$ $\ell$-adic Galois representations, proving Ramanujan–Petersson.

Let $X$ be a smooth projective geometrically connected curve over a finite field $\mathbb{F}_q$ with function field $F = \mathbb{F}_q(X)$ and adele ring $\mathbb{A}_F$. Fix a prime $\ell \nmid q$, an algebraic closure $\overline{\mathbb{Q}}_\ell$, and an isomorphism $\overline{\mathbb{Q}}_\ell \cong \mathbb{C}$. Let $r \ge 1$ be an integer.

**Theorem (Global Langlands correspondence for $\mathrm{GL}_r$ over function fields: Drinfeld for $r = 2$; L. Lafforgue for all $r \ge 1$).**

1. **Global bijection.** There is a canonical bijection $\pi \longleftrightarrow \sigma_\pi$ between:
   - isomorphism classes of cuspidal automorphic representations $\pi = \bigotimes'_v \pi_v$ of $\mathrm{GL}_r(\mathbb{A}_F)$ whose central character has finite order; and
   - isomorphism classes of irreducible continuous $\ell$-adic representations $\sigma$ from $\mathrm{Gal}(F^{\mathrm{sep}}/F)$ to $\mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ unramified outside a finite set of places of $X$ whose determinant has finite order,

   characterized uniquely by **unramified Frobenius–Satake matching**: at every place $v$ of $X$ outside the finite ramification locus, $\sigma_\pi$ is unramified at $v$, $\pi_v$ is unramified, and the eigenvalues of geometric Frobenius $\sigma_\pi(\mathrm{Frob}_v)$ coincide with the Satake parameters $A_{\pi_v}$ (up to the normalization shift $q_v^{(r-1)/2}$ when comparing with the unnormalized trace), so that $L_v(s, \pi_v) = \det(I_r - q_v^{-s} \sigma_\pi(\mathrm{Frob}_v))^{-1}$.
2. **Local–global compatibility and $L$- and $\varepsilon$-factors.** For every pair $\pi_1, \pi_2$ on $\mathrm{GL}_{r_1}, \mathrm{GL}_{r_2}$, $L(s, \pi_1 \times \pi_2)$ equals $L(s, \sigma_{\pi_1} \otimes \sigma_{\pi_2})$ and $\varepsilon(s, \pi_1 \times \pi_2)$ equals $\varepsilon(s, \sigma_{\pi_1} \otimes \sigma_{\pi_2})$; at every place $v$, $\sigma_\pi|_{W_{F_v}}$ matches $\pi_v$ under the positive-characteristic local Langlands correspondence of Laumon–Rapoport–Stuhler.
3. **Ramanujan–Petersson and Deligne purity.** For every cuspidal $\pi$ as above, every unramified Satake parameter has complex absolute value $1$ ($\lvert \alpha_{v,i} \rvert = 1$), and every irreducible $\ell$-adic local system on a dense open subset of $X$ with finite-order determinant is pure of weight $0$ (Deligne's purity conjecture).

## Expansion

Break into: (1) definition of the moduli stacks $\mathrm{Cht}^r_N$ of rank-$r$ Drinfeld shtukas with level-$N$ structure and two legs (zero and pole); (2) L. Lafforgue's Harder–Narasimhan truncation and smooth compactifications of $\mathrm{Cht}^{r, \le p}_N / a^{\mathbb{Z}}$; (3) comparison of the Grothendieck–Lefschetz–Fujiwara trace formula for Hecke–Frobenius correspondences on $H_c^*(\mathrm{Cht}^r_N, \overline{\mathbb{Q}}_\ell)$ with the Arthur–Selberg trace formula for $\mathrm{GL}_r(\mathbb{A}_F)$; (4) extraction of the automorphic-to-Galois correspondence and proof of purity of weight $0$; and (5) Galois-to-automorphic surjectivity via Grothendieck's functional equation for $\ell$-adic $L$-functions and the function-field converse theorem.

## Depends on

- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor-product factorization of cuspidal automorphic representations
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for unramified Satake parameters of $\mathrm{GL}_r(F_v)$

## Proof depends on

- [Arthur–Selberg invariant trace formula](arthur-selberg-invariant-trace-formula.md), for the Arthur–Selberg trace formula over function fields compared against shtuka cohomology
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for matching Hecke operators on shtukas with Satake parameters

## Sources

- L. Lafforgue, "Chtoucas de Drinfeld et correspondance de Langlands", Invent. Math. 147 (2002), 1–241, Théorème VI.2 and Corollaire VI.3 ([DOI](https://doi.org/10.1007/s002220100174)).
- V. G. Drinfeld, "Langlands' conjecture for GL(2) over functional fields", Proc. ICM Helsinki 1978, Vol. 2, Acad. Sci. Fennica, 1980, pp. 565–574 ([IMU](https://www.mathunion.org/icm/proceedings)).
