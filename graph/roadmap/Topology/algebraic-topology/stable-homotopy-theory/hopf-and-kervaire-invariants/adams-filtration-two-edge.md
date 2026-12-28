# The filtration-two edge homomorphism in the mod-2 Adams spectral sequence

Let $n$ be a positive integer such that $n\ne 2^i-1$ for every integer $i\ge 0$. Write $\pi_n^s$ for the stable stem in degree $n$. The classical mod-$2$ Adams spectral sequence of the sphere spectrum has an edge homomorphism

$$
f_n\colon \pi_n^s\longrightarrow E_2^{2,n+2}
=\operatorname{Ext}^{2,n+2}_{\mathcal A_2}(\mathbb F_2,\mathbb F_2),
$$

where $\mathcal A_2$ is the mod-$2$ Steenrod algebra.

Explicitly, write $G_n=(\pi_n^s)^\wedge_2$ for the $2$-adic completion and $F^sG_n$ for its decreasing Adams filtration. The edge homomorphism is the composite

$$
\pi_n^s\longrightarrow G_n=F^2G_n
\longrightarrow F^2G_n/F^3G_n
\cong E_\infty^{2,n+2}\hookrightarrow E_2^{2,n+2}.
$$

The first map is completion, the second is projection, and the last inclusion views the surviving classes in filtration two as classes on the second page.

## Depends on

- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Adams E-infinity term for spectra of finite type](../steenrod-algebra-and-adams-spectral-sequence/adams-spectral-sequence-e-infinity-identification.md)

## Proof depends on

- [The mod-2 Adams E2-page of the sphere through filtration two](adams-e2-through-filtration-two.md)
- [Serre finiteness theorem for homotopy groups of spheres](../unstable-to-stable-and-serre-finiteness/serre-finiteness-theorem.md)
- [Convergence and vanishing line of the Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/adams-spectral-sequence-convergence.md)

## Sources

- H. Miller, [*Kervaire invariant one (after M. A. Hill, M. J. Hopkins, and D. C. Ravenel)*](https://math.mit.edu/~hrm/papers/bourbaki-kervaire.pdf), Séminaire Bourbaki, Exp. 1029, *Astérisque* **348** (2012), §1.2, p. 1029–04 of the author's November 2010 text, for the edge homomorphism $f$ with $t=n+2$.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Definition 1.1.6 and Theorem 1.1.8, p. 3, for finiteness in positive stems; Theorem 2.1.1, pp. 41–42, the discussion before Definition 2.1.8, p. 44, and the proof of Theorem 2.1.1(b), p. 47, for the indexing and the filtration of the completed group.
