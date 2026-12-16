# A finite type representative with a periodic self-map

Fix a prime $p$ and $n>0$. There is a finite $p$-local spectrum $Y$
of type $n$ that admits a $v_n$ self-map in positive degree. At $n=0$ the sphere $\mathbb S_{(p)}$
with multiplication by $p$ gives the analogous witness in degree zero.

## Depends on

- [Chromatic type](chromatic-type.md)
- [Periodic self-map at a chromatic height](vn-self-map.md)
- [Sphere spectrum](../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/the-stable-infinity-category-of-spectra/stable-spectra-infinity-source/sphere-spectrum.md)

## Expansion

Start with the partially type-$n$ finite skeleton quotient of
$B(\mathbb Z/p)$ and its Steenrod operations. Use Smith's idempotent
on a finite smash power to obtain a strongly type-$n$ retract $Y$,
with the required Margolis homology vanishing and nonzero $K(n)$.
Then use the mod-$p$ Adams spectral sequence of the endomorphism
spectrum $DY\wedge Y$: locate the positive-degree class detecting
a power of $v_n$, use the comparison with finite Steenrod subalgebras
and the vanishing line to get a permanent power, and check the
actions at and away from height $n$ on its realized self-map.
This construction provides one witness at each height before
using thick generation to get maps on other finite spectra of that type.

## Sources

- Michael J. Hopkins and Jeffrey H. Smith, [“Nilpotence and stable homotopy theory II”](https://doi.org/10.2307/120991), *Annals of Mathematics* **148** (1998), 1–49, the construction of a periodic self-map and the periodicity theorem.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, §§6.2–6.4 and Appendix C, in particular Definition 6.2.3, Theorem 6.2.4, Lemmas 6.3.1–6.3.4 and the Smith construction.
- Jacob Lurie, [*The Periodicity Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture27.pdf), Lecture 27, Proposition 12 (the exact witness statement).
