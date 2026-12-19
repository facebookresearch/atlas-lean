# Two-term continuous cohomology and the completed cyclotomic tower

Let $p$ be prime and $G$ a compact Hausdorff abelian group with finite torsion subgroup $\Delta$ and $G/\Delta$ topologically isomorphic to the additive group $\mathbb Z_p$. Fix an element $\gamma$ whose image topologically generates $G/\Delta$. Let $V$ be a Banach space over $\mathbb Q_p$ with a continuous linear $G$-action, and $V^\Delta$ its subspace of $\Delta$-fixed vectors. Its continuous cochain cohomology is computed in degrees $0$ and $1$ by

$$
V^\Delta\xrightarrow{\ \gamma-1\ }V^\Delta,\qquad v\longmapsto\gamma v-v,
$$

with all other terms zero. In particular $H^n_{\mathrm{cont}}(G,V)=0$ for every integer $n\ge2$.

The completed cyclotomic tower is the special case $G=\Gamma_K$ and $\Delta=1$. Here $K$ is a complete discretely valued field of characteristic zero with perfect residue field of characteristic $p$, $K_\infty/K$ is its cyclotomic $\mathbb Z_p$-extension, $\Gamma_K=\operatorname{Gal}(K_\infty/K)$ and $\widehat K_\infty$ is the completion of $K_\infty$ for the extended absolute value with $|p|=p^{-1}$. Use the cyclotomic character $\chi$ on a chosen $\mathbb Z_p$ factor of the full cyclotomic Galois group, identified with $\Gamma_K$ by restriction. For every $i\in\mathbb Z$, take $V=\widehat K_\infty(i)$ with action $\sigma\cdot x=\chi(\sigma)^i\sigma(x)$. The vanishing reads

$$
H^n_{\mathrm{cont}}(\Gamma_K,\widehat K_\infty(i))=0\qquad(n\ge2).
$$

## Depends on

- [The ring of p-adic integers](../../../../../p-adic-numbers/p-adic-integers.md)
- [Continuous cohomology](../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md)
- [Cyclotomic character and Tate twists](../../../cyclotomic-character-and-tate-twists.md), for the character before restriction
- [Tate's normalized traces on a totally ramified Z_p-extension](tate-normalized-traces.md), for completion and the action on the tower after passage to a totally ramified tail
- [Almost étale condition and twisted invertibility in Sen's situation](tate-sen-formalism-for-an-infinitely-ramified-character.md), for the cyclotomic tower with a finite part
- [Continuous cochains on Z_p with inverse limit coefficients](../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cochains-on-z-p-with-inverse-limit-coefficients.md), for the integral computation once a stable lattice is chosen

## Proof depends on

- [Is Zero succ of is Unit nat Card](../../../../../../RepresentationTheory/group-cohomology/group-homology-and-cohomology/is-zero-succ-of-is-unit-nat-card.md), for the cohomology of the finite subgroup in positive degrees

## Expansion

- Compare continuous cochains for $G$ with those for $G/\Delta$ on the invariant subspace by finite averaging, checking continuity of the comparison.
- For a continuous $\mathbb Z_p$-action, construct a stable open bounded lattice $T$. Identify it with the inverse limit of $T/p^k T$, then compare continuous cochains on $T$ after inverting $p$ with those on $T[1/p]$.
- Check continuity and linearity for every integral twist, including negative powers. Relate the calculation to the trace decomposition at a sufficiently deep layer $K_m$: apply it separately to $K_m(i)$ and the twisted kernel of the normalized trace, compare with invertibility of the generator difference on that kernel and track restriction from $\Gamma_K$ to $\operatorname{Gal}(K_\infty/K_m)$.

## Sources

- K. S. Kedlaya, J. Pottharst and L. Xiao, [*Cohomology of arithmetic families of (φ, Γ)-modules*](https://arxiv.org/pdf/1203.5718v3#page=14), arXiv:1203.5718v3, Definition 2.1.20 and Remark 2.1.21, pp. 14–15, for the group hypotheses and the continuous two-term calculation, here with Banach coefficients. The [version record](https://arxiv.org/abs/1203.5718v3) of 19 November 2013 identifies this as the final refereed manuscript for the Journal of the American Mathematical Society (record read 19 December 2026).
- B. Bhatt, M. Morrow and P. Scholze, [*Integral p-adic Hodge theory*](https://www.numdam.org/item/PMIHES_2018__128__219_0.pdf#page=80), Publications Mathématiques de l’IHÉS 128 (2018), Lemma 7.3(ii), pp. 298–299, for the integral comparison used in the expansion.
- O. Brinon and B. Conrad, [*CMI Summer School Notes on p-adic Hodge Theory*](https://math.stanford.edu/~conrad/papers/notes.pdf#page=252), preliminary version of 24 June 2009, §14.1, p. 237, for the character and tower; proof of Proposition 14.3.2, p. 252, for the continuous cochain issue; proof of Theorem 14.3.4, pp. 253–254, for the twisted action on the completion, not for higher vanishing.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=116), book draft of 26 May 2022, §4.2.1, pp. 93–94, for the choice of cyclotomic factor; proof of Proposition 4.46, p. 106, for the application and the trace argument. The draft concerns absolute Galois cohomology; the assertion here is about the quotient.
