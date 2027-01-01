# Hecke–Frobenius fixed-point count on truncated Drinfeld shtukas

**Theorem (Lafforgue, §2.4, p. 393, fixed-point counting theorem).** Let $X/\mathbb F_q$ be a smooth projective geometrically connected curve with function field $F$ and adèle ring $\mathbb A_F$, let $r\ge 2$, and let $N\hookrightarrow X$ be a finite closed level subscheme. Choose an idèle $a\in\mathbb A_F^\times$ of nonzero degree and an element $h$ of the level-$N$ Hecke algebra of $\mathrm{GL}_r(\mathbb A_F)$. Thus $h$ is compactly supported and bi-invariant under the kernel of reduction modulo $N$ in $\prod_v\mathrm{GL}_r(\mathcal O_v)$, where $v$ ranges over the closed points of $X$ and $\mathcal O_v$ is the ring of integers of the completion at $v$. Normalize the Haar measure used for the Hecke operator $\pi(h)$ so that $\prod_v\mathrm{GL}_r(\mathcal O_v)$ has volume $1$.

Let $p:[0,r]\to\mathbb R_{\ge 0}$ be concave and affine on each unit interval, with $p(0)=p(r)=0$. Its slope drops at $1\le k\le r-1$ are $(p(k)-p(k-1))-(p(k+1)-p(k))$. Define $\mathrm{Cht}_N^{r,\le p}\subset\mathrm{Cht}_N^r$ as the open where the canonical Harder–Narasimhan polygon of the shtuka, normalized by subtracting the line joining its endpoints so that it vanishes at $0$ and $r$, is pointwise at most $p$. The idèle class group $F^\times\backslash\mathbb A_F^\times$ acts by tensoring the shtuka diagram with the pullback of the line bundle on $X$ with level-$N$ trivialization attached to the idèle class by the rank-one adèlic description. The tensor product uses the induced level trivialization and the Frobenius identification of the pullback from $X$. This action preserves the truncated open. Put $C_p=\mathrm{Cht}_N^{r,\le p}/a^{\mathbb Z}$, where $a^{\mathbb Z}$ acts by the powers of the class of $a$.

Take a closed point $x$ of $(X\setminus N)^2$ whose two projections $v_\infty,v_0$ are distinct and at which the local factors of $h$ are the spherical units. For a positive multiple $s$ of $\deg(x)$, set $s_\infty=s/\deg(v_\infty)$ and $s_0=s/\deg(v_0)$, where degrees are over $\mathbb F_q$. Write $\operatorname{Lef}_y(h\times\operatorname{Frob}^s,C_p)$ for the fixed-point count attached to the Hecke correspondence and the $s$-fold $q$-power Frobenius on the fiber over a geometric point supported by $y$. Average these counts for $y=(\operatorname{Frob}_X^k\times\operatorname{id}_X)(x)$, $1\le k\le r!$, where $\operatorname{Frob}_X$ is the $q$-power Frobenius of $X$.

If the successive slope drops of $p$ and the integers $\deg(v_\infty),\deg(v_0),s$ are sufficiently large in terms of $h$, this average is the following cuspidal term plus terms involving cuspidal Hecke eigenvalues of smaller ranks on proper Levi subgroups:

$$
q^{(r-1)s}\sum_{\pi}\operatorname{Tr}(\pi(h))
\left(\sum_{i=1}^r z_i(\pi_{v_\infty})^{-s_\infty}\right)
\left(\sum_{i=1}^r z_i(\pi_{v_0})^{s_0}\right).
$$

Here $\pi$ ranges over cuspidal automorphic representations of $\mathrm{GL}_r(\mathbb A_F)$ with finite-order central character trivial on $a$, and $\pi_v$ denotes the local component at $v$. Only nonzero Hecke traces contribute, and at the two spherical places the eigenvalues $z_i(\pi_v)$ use the convention $L_v(\pi,T)=\prod_{i=1}^r(1-Tz_i(\pi_v)^{-1})^{-1}$. The two legs therefore enter with opposite exponent signs in this convention. The count is not itself a trace of a Hecke-algebra action on the cohomology of $C_p$: the Hecke correspondences of the full shtuka stack do not in general stabilize the truncated open.

## Depends on

- [Two-legged Drinfeld shtukas with level structure](two-legged-drinfeld-shtukas-with-level-structure.md)
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the spherical parameters

## Proof depends on

- [Arthur–Selberg invariant trace formula](arthur-selberg-invariant-trace-formula.md), for the trace-formula framework; the comparison here uses the truncated trace of Lafforgue’s §2.3

## Sources

- L. Lafforgue, *Chtoucas de Drinfeld, Formule des Traces d’Arthur-Selberg et Correspondance de Langlands*, ICM 2002, vol. I, pp. 383–400, §1.2, p. 385 (Haar measure, Hecke algebra, and local-factor convention); §2.2, p. 389 (adèlic description of bundles with level); §2.3, pp. 390–391 (truncation polygon and slope condition); §2.4, p. 392 (idèle class action and truncated quotient); §2.4, p. 393, fixed-point counting theorem and the paragraphs after it, and §3, p. 394 (failure of Hecke stability) ([PDF](https://arxiv.org/pdf/math/0212399)).
