# Stabilization of the local Whittaker integral for split G₂

Let $k$ be a number field, $v$ a finite place, and $F=k_v$. Let $G$ be split simple of type $G_2$ over $F$. Choose a Borel subgroup $B=TU$ with split maximal torus $T$ and unipotent radical $U$. Let $P=MN$ be the maximal parabolic containing $B$ whose Levi subgroup $M$ contains $T$ and the root subgroups for the long simple root and its negative, and whose unipotent radical is $N$. Put $U_M=U\cap M$. Choose a representative $w\in N_G(T)(F)$ of $w_Gw_M$, where $w_G$ and $w_M$ are the longest Weyl elements for the positive roots determined by $B$ and $B\cap M$, respectively. This representative normalizes $U_M$. Let $\chi$ be a locally constant unitary character of $U(F)$ that is nontrivial on both simple root subgroups. Let $(\sigma,E)$ be the pullback through $M(F)\to (M/Z(M))(F)\simeq\mathrm{PGL}_2(F)$ of the $v$-component of a cuspidal automorphic representation of $\mathrm{PGL}_2$ over $k$. Fix a nonzero Whittaker functional $\ell$ on $E$ for the character $u\mapsto\chi(wuw^{-1})$ of $U_M(F)$.

For $m\in M(F)$, put $\delta_P(m)=|\det(\operatorname{Ad}(m)|_{\operatorname{Lie}N})|_F$, where $|\cdot|_F$ gives a uniformizer absolute value $q^{-1}$ for residue-field size $q$. For $s\in\mathbb C$, let $I(s,\sigma)$ consist of the smooth functions $f:G(F)\to E$ satisfying $f(mng)=\delta_P(m)^{1/2+s}\sigma(m)f(g)$ for $m\in M(F)$, $n\in N(F)$ and $g\in G(F)$; $G(F)$ acts by right translation. Fix a Chevalley maximal compact subgroup $K$ with $G(F)=P(F)K$. A flat section is a family $f_s\in I(s,\sigma)$ whose restriction to $K$ is independent of $s$. Fix a Haar measure $dn$ on $N(F)$ and an increasing sequence $(N_j)_{j\ge1}$ of compact open subgroups with union $N(F)$. For every $s\in\mathbb C$ and $f\in I(s,\sigma)$, the following integral is independent of $j$ once $j$ is sufficiently large:

$$
\int_{N_j}\ell\bigl(f(w^{-1}n)\bigr)\chi(n)^{-1}\,dn.
$$

## Depends on

- [Whittaker functionals over a nonarchimedean local field](local-whittaker-functional.md)

## Proof depends on

None.

## Sources

- F. Shahidi, “Functional equation satisfied by certain L-functions”, Compositio Mathematica 37 (1978), 171–207, Numdam: CM_1978__37_2_171_0, §3, Proposition 3.2, pp. 183–184; §4, Lemma 4.1, pp. 186–187, for the sections.
