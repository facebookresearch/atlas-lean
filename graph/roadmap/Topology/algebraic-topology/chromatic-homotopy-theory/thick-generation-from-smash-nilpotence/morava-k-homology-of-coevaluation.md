# Morava K-homology of coevaluation

Fix a prime $p$, a finite $p$-local spectrum $X$ and an integer $m\ge 0$.
Write $\mathbb S_{(p)}$ for the $p$-local sphere and $DX$ for the
$p$-local Spanier–Whitehead dual of $X$. Let

$$
F_X\xrightarrow{f_X}\mathbb S_{(p)}\xrightarrow{e_X}X\wedge DX
$$

be the fiber sequence of the coevaluation $e_X$ adjoint to $1_X$.
Put $R=K(m)_*$ and $V=K(m)_*X$, with $K(0)=H\mathbb Q$.
Under the Künneth and duality isomorphisms

$$
K(m)_*(X\wedge DX)\cong V\otimes_R V^\vee
                    \cong \operatorname{End}_R^*(V),
$$

$K(m)_*(e_X)$ sends $1\in R$ to the identity of $V$. The degree $d$
parts of the graded dual $V^\vee$ and the graded endomorphisms consist
of $R$-linear maps from $V$ to $R$ and to $V$, respectively, that raise
degree by $d$.

If $V\ne 0$, then $K(m)_*(e_X)$ is injective and $K(m)_*(f_X)=0$.
If $V=0$, then $K(m)_*(X\wedge DX)=0$.

## Depends on

- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md)
- [Stability of the infinity-category of spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/stable-infinity-category-sp.md), for the fiber sequence.
- [Morava K-theory](../morava-k-theory.md)

## Proof depends on

- [Morava K-theory](../morava-k-theory.md), for the graded field and the Künneth isomorphism.
- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md), for the evaluation and coevaluation identities.
- [Triangulated structure on the stable homotopy category](../../stable-homotopy-theory/spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md), for exactness on homology.

## Sources

- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, author's October 2026 revision, Theorem 5.2.1(i)–(ii), p. 50, and §5.3, p. 54.
- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Harvard Math 252x, Lecture 26, April 27, 2010, proof of Proposition 10, pp. 2–3.
- Jacob Lurie, [*Uniqueness of Morava K-Theory*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Harvard Math 252x, Lecture 24, April 27, 2010, Examples 4–5 and Remark 6, p. 1, for the field and Künneth conventions including height zero.
