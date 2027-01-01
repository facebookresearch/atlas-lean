# Slope-shifting monodromy on a trivially filtered module

Let $K$ be a complete discretely valued field of characteristic $0$ with perfect residue field $k$ of characteristic $p>0$.
Put $W=W(k)$ and $K_0=W[1/p]$, with Witt Frobenius $\sigma$ and valuation normalized by $v(p)=1$.
A $\varphi$-module over $K_0$ is a finite-dimensional vector space with a bijective $\sigma$-semilinear map $\varphi$.

Every $K_0$-linear map $f:A\to B$ between pure $\varphi$-modules of distinct slopes that satisfies
$f\varphi_A=\varphi_B f$ is zero.

Let $D$ be a $\varphi$-module over $K_0$ with a $K_0$-linear map $N$ satisfying $N\varphi=p\varphi N$.
For the decomposition $D=\bigoplus_{\mu\in\mathbb Q}D_\mu$ into pure pieces of slope $\mu$, one has
$N(D_\mu)\subseteq D_{\mu-1}$ for every $\mu\in\mathbb Q$, with absent pieces understood to be zero.

Give $D_K=K\otimes_{K_0}D$ the trivial filtration: $\operatorname{Fil}^i D_K=D_K$ for $i\le 0$ and
$\operatorname{Fil}^i D_K=0$ for $i\ge 1$. If $D$ is weakly admissible, then $D=D_0$ and $N=0$, including when $D=0$.

## Depends on

- [Weakly admissible filtered (φ, N)-modules](../weakly-admissible-filtered-phi-n-modules.md)
- [Dieudonné–Manin classification of φ-modules over K_0](dieudonne-manin-classification.md), for purity and the slope decomposition

## Proof depends on

- [Dieudonné–Manin classification of φ-modules over K_0](dieudonne-manin-classification.md), for the Newton number as a sum over slopes
- [The induced filtration on a stable subspace](../restrict-fil-fil.md)
- [The Hodge number](../hodge-number.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), Lemma 9.2, p. 217, for the implication from weakly admissible, which they call admissible, to $N = 0$ and
  slope $0$ (not read; unverified). The form given here and its proof are derived here.
