# Volume of the additive adele quotient

Let $K$ be a number field with discriminant $d_K$, ring of integers $\mathcal O_K$ and
adele ring $\mathbb A$. Use the restricted product $dx=\prod_v dx_v$ of the local
measures self-dual for the standard characters: real Lebesgue measure, twice complex
Lebesgue measure and, at finite $v$, the measure giving the valuation ring $\mathcal O_v$
mass $N(\mathfrak d_v)^{-1/2}$ for the local different $\mathfrak d_v$.
The product is normalized by products of local volumes on boxes with factor $\mathcal O_v$
at almost every finite place.

For the half-open fundamental parallelepiped $D_\infty$ of the mixed embedding of
$\mathcal O_K$ in $K_\infty=\prod_{v\mid\infty}K_v$, the two factors of the fundamental box
have volumes

$$
\operatorname{vol}_\infty(D_\infty)=\sqrt{|d_K|},\qquad
\operatorname{vol}_f\left(\prod_{v\text{ finite}}\mathcal O_v\right)=|d_K|^{-1/2}.
$$

The quotient Haar measure on $\mathbb A/K$ determined by $dx$ and **counting measure**
on the diagonal field $K$ therefore has total mass $1$.

## Depends on

- [Local additive measures](local-additive-measures.md), for the product normalization.
- [Local Fourier inversion](local-fourier-inversion.md), for self-duality with respect to the standard characters.
- [Integration over quotients](../../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md), for the normalization by counting measure on the diagonal field.
- [The adelic fundamental box](adelic-fundamental-domain.md), for the archimedean lattice and the chosen representatives.

## Proof depends on

- [Principal adeles on compact sets](principal-adeles-on-compacts.md), for discreteness and hence counting measure on $K$.
- [Lebesgue covolume of the ring of integers](../../discriminants-ramification/discriminants-of-number-fields/covolume-integer-lattice.md), before multiplying by $2$ at each complex place.
- [The discriminant ideal as the norm of the different](../../../../RingTheory/ramification/different-and-discriminant-ideals/discriminant-ideal-eq-span-norm.md), for its description over $\mathbb Z$.
- [The absolute norm of the discriminant ideal](../../discriminants-ramification/discriminants-of-number-fields/abs-norm-discriminant-ideal.md), for the global norm calculation.
- [The different under localization](../../../../RingTheory/ramification/different-and-discriminant-ideals/map-different-ideal-eq-localization-of-f.md), for the localization step, not completion.
- [Differents of completions and their norms](../../../../RingTheory/ramification/different-and-discriminant-ideals/differents-of-completions.md), for $\prod_{v\text{ finite}}N(\mathfrak d_v)=|d_K|$ and the finiteness of the nonunit factors.
- [Unfolding over the adelic box](adelic-periodization/set-integral-adelic-box-tsum-comp-add.md), for the quotient measure with counting measure on the fibers.

## Sources

- B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, §5.3, Proposition 5.5 and its proof, p. 28 (not read; unverified).
