# Double coset decomposition of K diag(p, 1) K in GL₂(ℚ_p)

For $G = \mathrm{GL}_2(\mathbb{Q}_p)$ and $K = \mathrm{GL}_2(\mathbb{Z}_p)$, the double coset $K \mathrm{diag}(p, 1) K$ decomposes into exactly $p + 1$ pairwise disjoint left $K$-cosets indexed bijectively by $\mathbb{P}^1(\mathbb{F}_p)$, while the central double coset $K \mathrm{diag}(p, p) K$ is a single coset.

Let $p$ be a prime number, $G = \mathrm{GL}_2(\mathbb{Q}_p)$, and $K = \mathrm{GL}_2(\mathbb{Z}_p)$. Denote by $v_p \colon \mathbb{Q}_p^\times \to \mathbb{Z}$ the $p$-adic valuation (normalized by $v_p(p) = 1$).

**Lemma (Explicit coset decompositions in $\mathrm{GL}_2(\mathbb{Q}_p)$).**

1. **Characterization of the double coset.** A matrix $g \in \mathrm{GL}_2(\mathbb{Q}_p)$ lies in $K \mathrm{diag}(p, 1) K$ if and only if $g \in M_2(\mathbb{Z}_p)$ and $v_p(\det g) = 1$. (If all four entries of $g \in M_2(\mathbb{Z}_p)$ were divisible by $p$, then $v_p(\det g) \ge 2$, so $v_p(\det g) = 1$ automatically forces the elementary divisors of $g$ over the PID $\mathbb{Z}_p$ to be $(1, p)$.)
2. **Left $K$-coset decomposition indexed by $\mathbb{P}^1(\mathbb{F}_p)$.** The double coset $K \mathrm{diag}(p, 1) K$ is the disjoint union of $p + 1$ left $K$-cosets:

    $$K \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix} K = \bigsqcup_{b=0}^{p-1} \begin{pmatrix} p & b \\ 0 & 1 \end{pmatrix} K \;\sqcup\; \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} K.$$

    Under the map $gK \mapsto g(\mathbb{Z}_p^2)/p\mathbb{Z}_p^2$, these $p + 1$ left $K$-cosets correspond bijectively to the $p + 1$ index-$p$ sublattices of $\mathbb{Z}_p^2$, hence to the $p + 1$ one-dimensional $\mathbb{F}_p$-subspaces of $\mathbb{F}_p^2 = \mathbb{Z}_p^2 / p\mathbb{Z}_p^2$, i.e. the points of $\mathbb{P}^1(\mathbb{F}_p)$: the coset $\begin{pmatrix} p & b \\ 0 & 1 \end{pmatrix} K$ maps to the line $\mathbb{F}_p (b, 1)^\top$ ($b \in \{0, \dots, p-1\}$) and $\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} K$ maps to the line $\mathbb{F}_p (1, 0)^\top$.
3. **Central double coset.** Because $\mathrm{diag}(p, p) = p I_2$ lies in the center of $G$,

    $$K \begin{pmatrix} p & 0 \\ 0 & p \end{pmatrix} K = \begin{pmatrix} p & 0 \\ 0 & p \end{pmatrix} K = p K$$

    consists of a single left (and right) $K$-coset.

Verification of pairwise disjointness: for $g_b = \begin{pmatrix} p & b \\ 0 & 1 \end{pmatrix}$ and $g_\infty = \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$, direct matrix multiplication gives

$$g_{b'}^{-1} g_b = \begin{pmatrix} 1 & (b - b')/p \\ 0 & 1 \end{pmatrix}, \qquad g_\infty^{-1} g_b = \begin{pmatrix} p & b \\ 0 & p^{-1} \end{pmatrix},$$

so $g_{b'}^{-1} g_b \in K \iff p \mid (b - b')$, while $g_\infty^{-1} g_b \notin K$ since $p^{-1} \notin \mathbb{Z}_p$. Taking transposes gives the analogous right $K$-coset decomposition.

## Depends on

- [Iwasawa decomposition and Haar integration for p-adic reductive groups](p-adic-iwasawa-decomposition.md), for $G = \mathrm{GL}_2(\mathbb{Q}_p)$, $K = \mathrm{GL}_2(\mathbb{Z}_p)$, and upper-triangular coset representatives
- [The decomposition of $\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$ into right cosets](../../../NumberTheory/modular-forms-q-series/hecke-operators/double-coset-diag-eq-i-union.md), for the classical $\Gamma_0(N)$ double coset decomposition parallel

## Proof depends on

- [Iwasawa decomposition and Haar integration for p-adic reductive groups](p-adic-iwasawa-decomposition.md), for the Smith normal form / Cartan and Iwasawa factorizations over $\mathbb{Z}_p$
- [The decomposition of $\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$ into right cosets](../../../NumberTheory/modular-forms-q-series/hecke-operators/double-coset-diag-eq-i-union.md), for the elementary matrix reduction argument

## Sources

- D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55, Cambridge University Press, 1997, §4.6 (Spherical representations, double coset decomposition for $\mathrm{GL}_2$) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
- B. H. Gross, "On the Satake isomorphism", LMS Lecture Note Ser. 254, Cambridge University Press, 1998, §4, pp. 228–230 ([DOI](https://doi.org/10.1017/CBO9780511662010.006)).
- J.-P. Serre, *Trees*, Springer, 1980 (reprinted in Springer Monographs in Mathematics, 2003), Chapter II, §1.1 (index-$p$ sublattices of $\mathbb{Z}_p^2$ and $\mathbb{P}^1(\mathbb{F}_p)$) ([DOI](https://doi.org/10.1007/978-3-642-61856-7)).
