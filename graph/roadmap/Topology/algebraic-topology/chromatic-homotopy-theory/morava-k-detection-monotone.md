# Morava K-theory detection of finite spectra is monotone in height

Fix a prime $p$. Let $K(n)$ denote Morava $K$-theory at $p$ for each integer $n\ge 0$, with $K(0)=H\mathbb Q$. Write $K(n)_*X=\pi_*(K(n)\wedge X)$, and say that $K(n)$ detects $X$ if this graded module is nonzero.

For every finite $p$-local spectrum $X$ and every integer $n>0$,

$$
K(n)_*X=0\quad\Longrightarrow\quad K(n-1)_*X=0.
$$

Consequently, if $K(m)$ detects $X$ at some height $m\ge 0$, then $K(n)$ detects $X$ for every $n\ge m$. If $X$ is nonzero, then $K(n)$ detects $X$ for all sufficiently large $n$. The zero spectrum is therefore the only finite $p$-local spectrum undetected at every finite height.

## Proof sketch

**Adjacent positive heights.** Suppose $n\ge 2$ and $K(n)_*X=0$. The partial-quotient localization lemma gives a nonzero complex-oriented ring spectrum $A$ of exact height $n-1$ with $A\wedge X\simeq 0$. Exact-height nonvanishing gives $K(n-1)\wedge A\not\simeq 0$. This smash is a module over $K(n-1)$, whose coefficient ring is a graded field. A homogeneous basis of its homotopy groups gives a wedge decomposition into suspensions of $K(n-1)$. At least one suspension occurs, so after smashing with $X$, a suspension of $K(n-1)\wedge X$ is a retract of the zero spectrum. Thus $K(n-1)_*X=0$.

**Height one.** In the cofiber construction of $K(1)$ over $MU_{(p)}$, retain both $p$ and the degree-$2(p-1)$ generator $v_1$, and invert $v_1$. The resulting ring spectrum $R_1$ has $\pi_*R_1=\mathbb Z_{(p)}[v_1^{\pm1}]$ and cofiber $R_1/p\simeq K(1)$. Finite cell induction and retracts make $\pi_*(R_1\wedge X)$ finitely generated over this noetherian graded ring. Each degree is finitely generated over $\mathbb Z_{(p)}$, because each homogeneous piece of the coefficient ring is zero or free of rank one over $\mathbb Z_{(p)}$. If $K(1)_*X=0$, the cofiber sequence makes multiplication by $p$ surjective in every degree. Nakayama's lemma gives $R_1\wedge X\simeq 0$. Now $R_1[1/p]\simeq H\mathbb Q\wedge R_1$ has homotopy ring $\mathbb Q[v_1^{\pm1}]$. As an $H\mathbb Q$-module it has an $H\mathbb Q$ summand, since its degree-zero homotopy is nonzero. Smashing this retract with $X$ gives $K(0)\wedge X\simeq 0$.

**Eventual detection.** Choose a finite cell decomposition of $X$ with cells in degrees from $a$ to $b$. If $X\not\simeq 0$, its ordinary mod-$p$ homology is nonzero. For every positive $n$ with $2(p^n-1)\ge b-a$, the cellular spectral sequence for $K(n)_*X$ collapses at its ordinary homology page. That page is nonzero, and its entries give the associated graded of a finite filtration, so $K(n)_*X\ne 0$. The assertion about every height above $m$ follows by iterating the contrapositive of the adjacent-height implication.

## Depends on

- [Finite spectra](../stable-homotopy-theory/finite-spectra.md)
- [Morava K-theory](morava-k-theory.md)

## Proof depends on

- [Annihilator localization of a partial Morava K-theory quotient](partial-morava-k-annihilator-localization.md)
- [A nonzero ring spectrum of exact height has nonzero Morava K-homology at that height](exact-height-morava-k-nonvanishing.md)
- [Mod-p homology detects nonzero finite p-local spectra](mod-p-detection-of-finite-spectra.md)
- [The Morava K-theory cellular spectral sequence for a short cell range](morava-k-short-cell-spectral-sequence.md)
- [Morava K-theory](morava-k-theory.md), for the cofiber construction and the splitting of modules over a graded field spectrum.
- Nakayama's lemma over $\mathbb Z_{(p)}$ and the identification of rationalization with smashing with $H\mathbb Q$.

## Sources

- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Math 252x Lecture 26 (2010), Remark 2 and Lemma 4, pp. 1–2, and Remark 5, p. 2.
- Jacob Lurie, [*Uniqueness of Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Math 252x Lecture 24 (2010), Definition 3, Examples 4–5, and Remark 6, p. 1, and Proposition 10, p. 2.
