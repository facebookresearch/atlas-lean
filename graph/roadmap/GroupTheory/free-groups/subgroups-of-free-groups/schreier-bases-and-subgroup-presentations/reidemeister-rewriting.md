# Reidemeister rewriting of a word using right cosets

Let $F=F(X)$ be free on a finite alphabet $X$. Given a presentation quotient $\pi:F\to G$ and a finite-index subgroup $H\le G$, put $U=\pi^{-1}(H)$. Choose a Schreier transversal for $U$ and write $\overline{u}$ for the representative of $Uu$. Let $Y$ be the alphabet indexed by the nonidentity elements $tx(\overline{tx})^{-1}$ for transversal words $t$ and $x\in X$.

For $w=a_1\cdots a_k$ with letters in $X^{\pm1}$, set $t_0=1$ and $t_i=\overline{a_1\cdots a_i}$. The rewrite $\tau(w)\in F(Y)$ reads the steps in that order. For $a_i=x$ it uses the symbol for $t_{i-1}x t_i^{-1}$; for $a_i=x^{-1}$ it uses the inverse of the symbol for $t_i x t_{i-1}^{-1}$. A step whose associated factor is the identity contributes no letter.

## Depends on

- [Group given by generators and relations](../../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Free group](../../free-group.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Index of a subgroup](../../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [Schreier transversal for a subgroup of a free group](schreier-transversal.md)
- [Reduced-word normal form of an element of a free group](../../reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Schreier Factor](../../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor.md)
- [Schreier Rep](../../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-rep.md)

## Sources

Source: R. Hartung, [*A Reidemeister-Schreier theorem for finitely L-presented groups*](https://arxiv.org/pdf/1108.2403v1), *International Electronic Journal of Algebra* 11 (2012), 125–159; arXiv:1108.2403v1, §3, definition of the Schreier map, the alphabet and the rewriting, pp. 6–7. See also the [journal version](https://www.ieja.net/files/papers/volume-11/Volume-10--2011/10-V11-2012.pdf), p. 132.

Source: L. Ribes and B. Steinberg, [*A Wreath Product Approach to Classical Subgroup Theorems*](https://arxiv.org/pdf/0812.0027v2), *L’Enseignement Mathématique* 56 (2010), 49–72; arXiv:0812.0027v2, §3.2, proof of Theorem 3.2.1, p. 8, for a step labeled by an inverse letter. See also the [journal version](https://ems.press/content/serial-article-files/44207), p. 58.
