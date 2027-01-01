# Normalized global Siegel intertwining operator for quasi-split unitary groups

Let $E/F$ be a quadratic extension of number fields, with adele rings $\mathbb A_E$ and $\mathbb A_F$. Write $\epsilon$ for the quadratic idele class character of $F$ associated with $E/F$, whose kernel is the norm subgroup of the idele class group. Fix integers $0<m<n$ and a unitary character $\chi$ of $\mathbb A_E^\times/E^\times$ restricting to $\epsilon^m$ on $\mathbb A_F^\times$. Let $G_n\subset\operatorname{Res}_{E/F}\mathrm{GL}_{2n}$ be the quasi-split unitary group over $F$ defined by $gJg^*=J$, with $J=\begin{pmatrix}0&1_n\\-1_n&0\end{pmatrix}$, where $1_n$ is the identity matrix and $*$ is conjugate transpose for $E/F$.

Write $\operatorname{Herm}_n(F)$ and $\operatorname{Herm}_n(\mathbb A_F)$ for the additive groups of matrices fixed by $*$ in $M_n(E)$ and $M_n(\mathbb A_E)$, respectively. The Siegel parabolic $P_n=M_nN_n$ has Levi subgroup given on adelic points by $m(a)=\operatorname{diag}(a,(a^*)^{-1})$ for $a\in\mathrm{GL}_n(\mathbb A_E)$, and unipotent radical given by $u(b)=\begin{pmatrix}1_n&b\\0&1_n\end{pmatrix}$ for $b\in\operatorname{Herm}_n(\mathbb A_F)$. Fix the standard maximal compact subgroup $K$ of $G_n(\mathbb A_F)$ used in the Siegel induction. For $s\in\mathbb C$, the normalized induced representation $I_n(s,\chi)$ is realized on smooth right $K$-finite functions $f_s:G_n(\mathbb A_F)\to\mathbb C$ satisfying

$$
f_s(m(a)u(b)g)=\chi(\det a)|\det a|_{\mathbb A_E}^{s+n/2} f_s(g)
$$

for all such $a,b$ and all $g\in G_n(\mathbb A_F)$, with $|\cdot|_{\mathbb A_E}$ the standard idelic norm.

Put $w=J^{-1}$. For a holomorphic section $s\mapsto f_s\in I_n(s,\chi)$, the unnormalized global operator is given for $\operatorname{Re}s>n/2$ by

$$
(M(s)f_s)(g)=\int_{\operatorname{Herm}_n(\mathbb A_F)} f_s(wu(b)g)\,db,
$$

and elsewhere by meromorphic continuation. The additive Haar measure $db$ gives the quotient by $\operatorname{Herm}_n(F)$ volume one.

Let $L_F(z,\eta)$ denote the complete Hecke $L$-function of an idele class character $\eta$ of $F$, formed from the local factors at all places, including the archimedean places, and continued meromorphically. Set

$$
a(s)=\prod_{j=1}^{n}L_F(2s-n+j,\epsilon^{m+j-1}),\qquad b(s)=\prod_{j=1}^{n}L_F(2s+n+1-j,\epsilon^{m+j-1}).
$$

The normalized global Siegel intertwining operator is the meromorphic family $M^\circ(s)\colon I_n(s,\chi)\to I_n(-s,\chi)$ given by $M^\circ(s)=\bigl(b(s)/a(s)\bigr)M(s)$.

## Depends on

- [Siegel Eisenstein series on unitary groups](siegel-eisenstein-series-on-unitary-groups.md)
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md)
- [Global functional equation and meromorphic continuation of Hecke L-functions](../abelian-langlands-and-tate-thesis/global-functional-equation-hecke-l-functions.md)

## Proof depends on

None.

## Sources

- S. Yamana, "On the Siegel–Weil formula: the case of singular forms", Compositio Mathematica 147 (2011), 1003–1021, doi:10.1112/S0010437X11005379, §§1.1–1.2, pp. 1005–1007; §3.1, Case 2, p. 1009; §4, p. 1012.
