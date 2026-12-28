# A cofiber filtration for thick generation

Let $p$ be prime and let $X$ and $Y$ be finite $p$-local spectra. Write
$\mathbb S_{(p)}$ for the $p$-local sphere. For $Z=X,Y$, denote its
Spanier–Whitehead dual by $DZ$ and the coevaluation adjoint to $1_Z$ by
$e_Z\colon\mathbb S_{(p)}\to Z\wedge DZ$. Let
$F\xrightarrow{f}\mathbb S_{(p)}\xrightarrow{e_X}X\wedge DX$ be a fiber
sequence. Suppose that for some integer $k\ge 1$ the map

$$
(e_Y\circ f)^{\wedge k}\colon F^{\wedge k}\longrightarrow (Y\wedge DY)^{\wedge k}
$$

is nullhomotopic. Then $f^{\wedge k}\wedge 1_Y\colon F^{\wedge k}\wedge Y\to Y$
is nullhomotopic as well.

Set $C_0=0$ and, for $1\le j\le k$, put

$$
C_j=\operatorname{cofib}\bigl(F^{\wedge j}\wedge Y
        \xrightarrow{f^{\wedge j}\wedge 1_Y}Y\bigr).
$$

The spectrum $Y$ is a retract of $C_k$. The filtration of $C_k$ has
cofiber sequences

$$
F^{\wedge(j-1)}\wedge Y\wedge X\wedge DX
   \longrightarrow C_j\longrightarrow C_{j-1}
   \qquad (1\le j\le k),
$$

where $F^{\wedge 0}=\mathbb S_{(p)}$. Every thick subcategory of finite
$p$-local spectra containing $X$ contains all the $C_j$ and $Y$.
Here thick means full, stable and closed under retracts.

## Depends on

- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md)
- [Triangulated structure on the stable homotopy category](../../stable-homotopy-theory/spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)

## Proof depends on

- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md), for the adjunction with the endomorphism spectrum of $Y$.
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md), for iterated multiplication with unit $e_Y$.
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md), for preservation of cofibers.
- [Triangulated structure on the stable homotopy category](../../stable-homotopy-theory/spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md), for the cofibers of a composite and of a null map.
- [Smashing with a finite spectrum preserves thick subcategories](finite-smash-closure.md), for the layers of the filtration.

## Sources

- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Harvard Math 252x, Lecture 26, April 27, 2010, Remark 2, p. 1, and the part of the proof of Proposition 10 after smash nilpotence, p. 3.
- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, author's October 2026 revision, Lemma 5.2.2 and the proof of Corollary 5.1.6, p. 52, for the cofiber sequences and endomorphism multiplication; §5.3, pp. 53–54, for the thick subcategory and retract conclusions.
