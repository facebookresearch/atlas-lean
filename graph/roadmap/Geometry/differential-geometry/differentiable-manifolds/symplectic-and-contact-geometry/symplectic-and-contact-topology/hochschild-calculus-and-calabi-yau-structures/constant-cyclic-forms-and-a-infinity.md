# Constant cyclic forms and cyclic multiplications

Let $A$ be a finite-dimensional uncurved $A_\infty$-algebra over a field $k$ of characteristic zero. Write $W=A[1]$, with $W^j=A^{j+1}$, and use the degree-one shifted operations $m_r:W^{\otimes r}\to W$ for $r\ge 1$. Choose a homogeneous basis $e_1,\ldots,e_N$ of $W$ with dual coordinates $x_1,\ldots,x_N$. Let $Q$ be the continuous internal-degree-one derivation of $k\langle\!\langle x_1,\ldots,x_N\rangle\!\rangle$, with product rule $Q(ab)=Q(a)b+(-1)^{|a|}aQ(b)$ for $a$ homogeneous of internal degree $|a|$. For $1\le i\le N$ its values on the generators are

$$
Q(x_i)=\sum_{r\ge 1}\sum_{j_1,\ldots,j_r=1}^N m^i_{j_1,\ldots,j_r}\,x_{j_1}\cdots x_{j_r},
$$

where $m^i_{j_1,\ldots,j_r}$ is the $e_i$-coordinate of $m_r(e_{j_1},\ldots,e_{j_r})$. On cyclic forms let $L_Q$ be induced by the continuous derivation of internal degree one and form degree zero that sends $x_i$ to $Q(x_i)$ and $dx_i$ to $d(Q(x_i))$; its product rule uses the internal degree. For a homogeneous bilinear form $\beta:W\otimes W\to k$ with zero left radical and $\beta(a,b)=-(-1)^{|a||b|}\beta(b,a)$ on homogeneous inputs, put $\omega_\beta=\sum_{i,j=1}^N\beta(e_i,e_j)[dx_i\,dx_j]$, with brackets denoting cyclic classes. Then $L_Q\omega_\beta=0$ if and only if, for every $r\ge 1$ and all homogeneous $a_1,\ldots,a_{r+1}\in W$,

$$
\beta(m_r(a_1,\ldots,a_r),a_{r+1})=(-1)^{|a_1|\sum_{j=2}^{r+1}|a_j|}\beta(m_r(a_2,\ldots,a_{r+1}),a_1).
$$

Here all input degrees are those of $W$.

## Depends on

- [The completed cyclic de Rham complex](formal-cyclic-de-rham-complex.md)
- [Cyclic $A_\infty$-algebras and proper Calabi–Yau pairings](cyclic-a-infinity-algebras-and-weak-proper-calabi-yau-structures.md)

## Proof depends on

None.

## Sources

- C.-H. Cho and S. Lee, “Notes on Kontsevich–Soibelman's theorem about cyclic $A_\infty$-algebras,” Int. Math. Res. Not. IMRN (2011), no. 22, 5132–5166, doi:10.1093/imrn/rnq191, arXiv:1002.3653v2, §2.2 and Lemma 4.1, including equation (4.1).
