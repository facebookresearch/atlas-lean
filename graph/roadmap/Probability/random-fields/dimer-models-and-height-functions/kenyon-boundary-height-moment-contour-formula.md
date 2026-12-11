# Contour formula for mixed boundary-component height moments

Let $U$ be a bounded domain with outer boundary $D_0$ and smooth inner boundary components $D_1,\ldots,D_k$, each boundary marked as in §5.3. Use the Temperleyan approximants of §2.1 and §5.3: remove the outer $B_1$ square, add a $B_0$ square sharing only one side with the polyomino at each inner boundary, and require the marked squares and boundary curves to approximate their continuum counterparts within $O(\varepsilon)$, with the directed tangent and straight-near-mark conventions of §5.3. Give the tilings the uniform law. In the setup of §6.1, choose a smooth boundary point different from the exposed mark on each component and lattice corners there with the same parity as the outer representative, of type $B_1$ for their lower-left square convention. The approximants have a horizontal segment near each of those representatives, with interior below that segment. Write $H_j^\varepsilon$ for the height at the representative of the $j$th inner component, with the outer representative of height zero.

Fix $n_1,\ldots,n_k\ge0$ and $N=\sum_jn_j\ge1$. Choose $N$ pairwise disjoint piecewise smooth contours $\gamma_1,\ldots,\gamma_N$, oriented from the outer boundary to the inner boundary components, with $n_j$ endings on $D_j$. Use contours away from the exposed marks. Let $F_0,F_1$ denote the analytic kernel functions in §5.3, and put $F_+=F_0+F_1$ and $F_-=F_0-F_1$. For a choice of signs $s_1,\ldots,s_N\in\{-1,1\}$ define $M_{ij}=0$ if $i=j$; for $i\ne j$ its $(+,+),(-,+),(+,-),(-,-)$ entries are respectively $F_+(z_i,z_j),F_-(z_i,z_j),\overline{F_-(z_i,z_j)},\overline{F_+(z_i,z_j)}$. Write $dz_i^{(+)}=dz_i$ and $dz_i^{(-)}=d\bar z_i$.

Then the limit of $\mathbb E\bigl[\prod_{j=1}^k(H_j^\varepsilon-\mathbb EH_j^\varepsilon)^{n_j}\bigr]$ is

$$
\sum_{s_1,\ldots,s_N\in\{-1,1\}}s_1\cdots s_N
\int_{\gamma_1}\!\cdots\!\int_{\gamma_N}\det(M)\,dz_1^{(s_1)}\cdots dz_N^{(s_N)}.
$$

## Depends on

- [Thurston’s integer domino height](thurston-dimer-height-function.md)
- [Asymptotics of Kenyon’s inverse Kasteleyn coupling function](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Proof depends on

- [Determinant of centered domino edge indicators](kenyon-centered-edge-determinant.md)
- [Kenyon’s determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Asymptotics of Kenyon’s inverse Kasteleyn coupling function](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Expansion

State the lattice-path identity (11)–(13), pp. 784–785: use separate, disjoint paths for the factors, even-length straight segments, and the paired indicators for crossings with opposite colour on the left. State the bound for rescaled coupling entries on separated contours near the boundary, as used after (18), and the parity sum and continuum limit (19)–(21), pp. 786–788. These are separate prerequisites from the centered-edge determinant itself.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, §5.3, pp. 774–775 (kernel definitions); §6.1, Proposition 20 and Eqs. (9)–(10), pp. 783–784 (height moments and contours); the proof, pp. 784–788, in particular Eqs. (11)–(13) for the signed crossing sums and Eqs. (19)–(21) for the passage to the continuum.
