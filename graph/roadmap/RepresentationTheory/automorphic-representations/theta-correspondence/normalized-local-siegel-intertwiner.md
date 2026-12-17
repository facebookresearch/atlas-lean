# Normalized local Siegel intertwining operator

Let $F$ be a local field of characteristic zero, let $E$ be a quadratic field extension of $F$ or $F\times F$, and write $x\mapsto\bar x$ for the nontrivial $F$-automorphism of $E$. Let $n\geq 1$ be an integer, let $s\in\mathbb C$, and let $\chi:E^\times\to\mathbb C^\times$ be a continuous quasicharacter. Write $\chi_F$ for its restriction to $F^\times$, embedded diagonally in the split case, and put $\widehat\chi(x)=\chi(\bar x)^{-1}$. Let $\varepsilon_{E/F}$ be the quadratic character of $F^\times$ with kernel $N_{E/F}(E^\times)$ in the field case and the trivial character in the split case, where $N_{E/F}(x)=x\bar x$.

Put $X^*={}^{t}\bar X$, let $1_n$ be the $n\times n$ identity matrix, and set $J=\begin{pmatrix}0&1_n\\-1_n&0\end{pmatrix}$ and $G=\{g\in\mathrm{GL}_{2n}(E):gJg^*=J\}$. Let $P$ be its block upper triangular Siegel parabolic, with Levi elements $m(a)=\operatorname{diag}(a,(a^{-1})^*)$ for $a\in\mathrm{GL}_n(E)$ and unipotent elements $n(b)=\begin{pmatrix}1_n&b\\0&1_n\end{pmatrix}$ for $b\in H_n=\{b\in M_n(E):b^*=b\}$. Fix a maximal compact subgroup $K$ of $G$ such that $G=PK$. The normalized induced representation $I_n(s,\chi)$ consists of functions $f:G\to\mathbb C$ that are locally constant if $F$ is nonarchimedean and smooth and right $K$-finite if $F$ is archimedean. Here right $K$-finite means that the right translates by $K$ span a finite-dimensional space. The functions satisfy

$$
f(m(a)n(b)g)=\chi(\det a)|\det a|_E^{s+n/2}f(g)
$$

for all $a\in\mathrm{GL}_n(E)$, $b\in H_n$, and $g\in G$. The absolute value on a nonarchimedean field with residue cardinality $q$ sends a uniformizer to $q^{-1}$; on $\mathbb R$ it is the usual absolute value, on $\mathbb C$ it is the squared modulus, and for $E=F\times F$ it is the product of the two absolute values. A section $s\mapsto f_s\in I_n(s,\chi)$ is standard if $f_s|_K$ is independent of $s$. A holomorphic section is a finite linear combination of standard sections with entire scalar coefficient functions of $s$.

Fix an additive Haar measure $db$ on $H_n$. For sufficiently large $\operatorname{Re}s$, the standard intertwining integral on a holomorphic section is

$$
(M(s,\chi)f_s)(g)=\int_{H_n}f_s(Jn(b)g)\,db.
$$

The normalized local Siegel intertwining operator $M^*(s,\chi)$ is the meromorphic family of intertwining operators from $I_n(s,\chi)$ to $I_n(-s,\widehat\chi)$ obtained by continuing, on holomorphic sections, the assignment $f_s\mapsto a_n(s,\chi)^{-1}M(s,\chi)f_s$ from that right half-plane, where

$$
a_n(s,\chi)=\prod_{j=1}^{n}L_F(2s-j+1,\chi_F\varepsilon_{E/F}^{n+j}).
$$

Here $L_F(u,\eta)$ denotes the local Tate $L$-factor of the quasicharacter $\eta$ of $F^\times$.

## Depends on

- [Jacquet modules of the Weil representation and degenerate principal series](jacquet-modules-of-the-weil-representation.md)
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md)

## Proof depends on

None.

## Sources

- S. Yamana, "The Siegel–Weil formula for unitary groups", Pacific J. Math. 264 (2013), 235–257, doi:10.2140/pjm.2013.264.235, Notation, pp. 237–238, and §1, pp. 238–241, especially the formulas preceding Lemma 1.2, specialized to degree one over the quadratic algebra.
