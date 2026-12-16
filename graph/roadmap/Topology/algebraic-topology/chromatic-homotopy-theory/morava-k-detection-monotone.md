# Morava K-theory detection of finite spectra is monotone in height

Fix a prime $p$ and let $X$ be a finite $p$-local spectrum. For $n>0$,
if $K(n)_*X=0$ then $K(n-1)_*X=0$. In particular, once $K(m)$ detects
$X$ it is detected at every height $n\ge m$. If $X$ is nonzero, $K(n)$
detects it for all sufficiently large $n$; the zero finite spectrum is
the only one undetected at every finite height.

## Proof sketch

For adjacent positive heights, form an $MU_{(p)}$-module $R$ by keeping
both $v_{n-1}$ and $v_n$ in the cofiber construction of $K(n)$, still
inverting $v_n$. Then $\pi_*R=\mathbb F_p[v_{n-1},v_n^{\pm1}]$ and
$R/v_{n-1}\simeq K(n)$. The graded homology $R_*X$ is finitely generated
over this noetherian ring by finite cell induction and retracts.
The degree-zero ring is $\mathbb F_p[t]$ for a degree-zero monomial
$t=v_{n-1}^a v_n^{-b}$ with $a,b>0$ minimal. Vanishing of $K(n)_*X$
makes $v_{n-1}$, and hence $t$, invertible on homology. The modules
in any one $v_n$-period are consequently finitely generated torsion
$\mathbb F_p[t]$-modules. Invert a common nonzero annihilator divisible
by $t$. The localization kills $R_*X$, and its coefficient law has
height exactly $n-1$. Its smash with $K(n-1)$ is a nonzero graded-field
module and contains a suspension of $K(n-1)$ as a retract. This
implies $K(n-1)_*X=0$. At height one, keep $p$ instead of $v_{n-1}$:
the degree-zero coefficient ring is $\mathbb Z_{(p)}$, so Nakayama's
lemma applies when multiplication by $p$ is invertible on $R_*X$.
Inverting $p$ in $R$ then detects rational homology.

For sufficiently large $n$, the spacing $2(p^n-1)$ between coefficient
degrees exceeds the finite cellular range. The cellular spectral
sequence has no differential after its ordinary mod-$p$ homology page,
so a nonzero finite $p$-local spectrum has nonzero $K(n)$-homology.

## Depends on

- [Finite spectra](../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/finite-spectra.md)
- [Morava K-theory](morava-k-theory.md)

## Proof depends on

- [Morava K-theory](morava-k-theory.md), for its relative cofiber construction and graded-field module argument.
- [Height of a formal group law](../complex-oriented-cohomology/formal-group-law-height-and-strict-isomorphisms/formal-group-height.md), to identify the height after localization.

## Expansion

Separate the partial $MU_{(p)}$-module quotient and the finite-period
annihilator argument from the exact-height nonvanishing theorem for
the localized ring. Include the height-one rational calculation. For
eventual detection, separate mod-$p$ detection of nonzero finite
$p$-local spectra from collapse of their cellular spectral sequence
when the coefficient period exceeds the cell range.

## Sources

- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Lecture 26, Lemma 4 and Remark 5.
- Jacob Lurie, [*Uniqueness of Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Lecture 24, Remark 6 and Proposition 10, for the graded-field and exact-height input.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Appendix A, Theorem A.3.7, for the cellular spectral sequence.
