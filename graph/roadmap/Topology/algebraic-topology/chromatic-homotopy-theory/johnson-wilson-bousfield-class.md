# Bousfield class of Johnson–Wilson theory

Fix a prime $p$ and let $n\geq 0$. For every spectrum $X$,
$E(n)\wedge X$ is zero if and only if $K(i)\wedge X$ is zero for all
$0\leq i\leq n$. Here $E(0)=K(0)=H\mathbb Q$. This is the equality
of Bousfield classes
$\langle E(n)\rangle=\langle K(0)\vee\cdots\vee K(n)\rangle$,
where the Bousfield class of a spectrum is determined by which smash
products with it are zero.

The height bound follows by induction from the equivalence of Bousfield
classes of $E(n)$ and $E(n-1)\vee K(n)$. It concerns acyclic spectra;
the spectra representing the homology theories need not split as wedges.

## Depends on

- [Johnson–Wilson theory](johnson-wilson-theory.md)
- [Morava K-theory](morava-k-theory.md)
- [Smash product of spectra](../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/smash-product-of-spectra.md)

## Expansion

Separate the adjacent-height step
$\langle E(n)\rangle=\langle E(n-1)\vee K(n)\rangle$
from the induction beginning at $E(0)=K(0)$. For the
adjacent-height step, identify the Bousfield class of the
periodic spectrum $v_n^{-1}BP$ and track the quotient by
the lower height ideal when comparing $E(n-1)$ and $K(n)$.
A coefficient-ring quotient alone does not establish the equality
of acyclic spectra.

## Sources

- Jacob Lurie, [*The Bousfield Classes of E(n) and K(n)*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture23.pdf), Lecture 23, Proposition 2.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Theorem 7.3.2(a)–(d).
