# Contour formula for mixed boundary-component height moments

Let $U\subset\mathbb C$ be a bounded domain with outer boundary $D_0$ and inner boundary components $D_1,\ldots,D_k$. Every boundary component is smooth or piecewise smooth with one-sided tangent limits at its corners. Mark $d_j\in D_j$ for $0\le j\le k$ as in §5.3. Use the mesh-$\varepsilon$ Temperleyan approximants of §2.1 and §5.3 as $\varepsilon\downarrow0$: remove the outer $B_1$ square, add a $B_0$ square sharing only one side with the polyomino at each inner boundary, and require the marked squares and boundary curves to approximate their continuum counterparts within $O(\varepsilon)$, with the directed tangent and straight-near-mark conventions of §5.3. Give the tilings the uniform law. In the setup of §6.1, choose a smooth boundary point different from the exposed mark on each component and lattice corners there with the same parity as the outer representative, of type $B_1$ for their lower-left square convention. The approximants have a horizontal segment near each of those representatives, with interior below that segment. Write $H_j^\varepsilon$ for the height at the representative of the $j$th inner component, with the outer representative of height zero.

Fix nonnegative integers $n_1,\ldots,n_k$ and put $N=\sum_{j=1}^k n_j$. A factor with exponent zero is $1$. If $N=0$, the mixed moment is $1$ at every mesh and no contours are needed. For $N\ge1$, choose $N$ pairwise disjoint piecewise smooth contours $\gamma_1,\ldots,\gamma_N$, oriented from the outer boundary to the inner boundary components, with $n_j$ endings on $D_j$. Use contours away from the exposed marks. Use the multiply connected kernels $F_0,F_1$ of §5.3 (pp. 774–775). For a fixed interior source $v$, each is holomorphic in the target $w$ except for the pole of residue $1/\pi$ at $w=v$, and may have simple poles at the inner marks $d_1,\ldots,d_k$. Both vanish at the outer mark $d_0$. On the boundary off the poles, $F_0(v,\cdot)$ has real part zero and $F_1(v,\cdot)$ has imaginary part zero. Put $F_+=F_0+F_1$ and $F_-=F_0-F_1$. For a choice of signs $s_1,\ldots,s_N\in\{-1,1\}$ and points $z_i\in\gamma_i$, set $M_{ii}=0$. For $i\ne j$, set $M_{ij}$ to $F_+(z_i,z_j)$, $F_-(z_i,z_j)$, $\overline{F_-(z_i,z_j)}$, or $\overline{F_+(z_i,z_j)}$ according as $(s_i,s_j)$ is $(+,+)$, $(-,+)$, $(+,-)$, or $(-,-)$, respectively. Write $dz_i^{(+)}=dz_i$ and $dz_i^{(-)}=d\bar z_i$.

Then the limit of $\mathbb E\bigl[\prod_{j=1}^k(H_j^\varepsilon-\mathbb EH_j^\varepsilon)^{n_j}\bigr]$ is

$$
(-i)^N\sum_{s_1,\ldots,s_N\in\{-1,1\}}s_1\cdots s_N
\int_{\gamma_1}\!\cdots\!\int_{\gamma_N}\det(M)\,dz_1^{(s_1)}\cdots dz_N^{(s_N)}.
$$

## Depends on

- [Thurston’s integer domino height](thurston-dimer-height-function.md)
- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Residue of a function at a point](../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/residue.md): the residue $1/\pi$ of the kernels at the source.

## Proof depends on

- [Determinant of centered domino edge indicators](kenyon-centered-edge-determinant.md)
- [Kenyon’s determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)

## Expansion

State the lattice-path identity (11)–(13), pp. 784–785: use separate, disjoint paths for the factors, even-length straight segments, and the paired indicators for crossings with opposite colour on the left. State the bound for rescaled coupling entries on separated contours near the boundary, as used after (18), and the parity sum and continuum limit (19)–(21), pp. 786–788. State and link the marked-domain kernel definition and convergence with inner boundary components, not the single-mark Jordan-domain result. Include the inner-mark Green-function terms of Eq. (6) and the zero-net-current condition selecting their coefficients for a single-valued conjugate (§5.3, pp. 776–777). For the conformal comparison of these integrals, state and link Proposition 15, Eqs. (7)–(8), pp. 778–779, for maps preserving all marks: the source-variable weights are $f'$ for $F_+$ and $\overline{f'}$ for $F_-$.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, §2.3, pp. 765–766 (one-sided tangent limits at corners); §5.3, pp. 774–777 (the kernels, inner poles and Eq. (6)); Proposition 15, Eqs. (7)–(8), pp. 778–779 (covariance); §6.1, Proposition 20 and Eqs. (9)–(10), pp. 783–784 of the journal edition (including $(-i)^N$ in the contour formula). The proof, pp. 784–788, gives the signed crossing sums in (11)–(13) and the differential phase and continuum limit in (19)–(21).
