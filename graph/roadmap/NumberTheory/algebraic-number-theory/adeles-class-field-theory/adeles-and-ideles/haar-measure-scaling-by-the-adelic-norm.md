# Haar measure of the adeles scales by the adelic norm

Let $K$ be a number field with adele ring $\mathbb A_K$, and let $a$ be an idele of $K$. Regard $a$ as a [unit of the adele ring](units-equiv.md), so that $x\mapsto ax$ is an automorphism of the topological additive group $\mathbb A_K$. Let $|a|>0$ be the [adelic norm](adelic-norm.md) of $a$. Then for every [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $\mu$ on the additive group of $\mathbb A_K$ and every Borel set $S\subseteq\mathbb A_K$,

$$
\mu(aS)=|a|\,\mu(S),
$$

where both sides may be infinite. In other words, the adelic norm is the [distributive Haar character](../../../../MeasureTheory/haar-measure/the-distributive-haar-character/the-scaling-homomorphism-of-an-additive-haar-mea.md) of the ideles acting on $\mathbb A_K$ by multiplication. In particular, multiplication by an idele of adelic norm $1$ preserves $\mu$.

## Depends on

- [Adelic norm](adelic-norm.md)
- [Ideles as units of the adele ring](units-equiv.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [The scaling homomorphism of an additive Haar measure](../../../../MeasureTheory/haar-measure/the-distributive-haar-character/the-scaling-homomorphism-of-an-additive-haar-mea.md)

## Proof depends on

- [Haar modulus of an idele with trivial finite part](../adelic-groups-and-measures/the-haar-character-of-ideles-with-trivial-finite/distrib-haar-char-eq-prod-norm-pow-mult.md), for the infinite places
- [Compactness of the completed ring of integers](is-compact-adic-completion-integers.md), for a compact neighbourhood of zero in the adele ring
- [Finite residue field of a completed number ring](finite-residue-field.md), for the scaling by a uniformizer at a finite place

## Expansion

The statement and its proof are derived here. The proof treats the infinite places, the ideles that are integral units at every finite place, and a uniformizer at one finite place; these generate the ideles. It remains to compare the statement with a published one.

## Sources

- J. T. Tate, "Fourier analysis in number fields, and Hecke's zeta-functions", in *Algebraic Number Theory*, ed. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967, §4.1 and §4.3, for the background on the additive Haar measure of the adeles and the absolute value of an idele.
- The statement in this form, for every idele and every Haar measure, and its proof are derived here.
