# Normalizing a periodic self-map

Fix a prime $p$ and an integer $n\ge 1$. Let $X$ be a finite $p$-local spectrum and let $f\colon\Sigma^dX\to X$ be a $v_n$ self-map, where $d\in\mathbb Z$. Write $K(n)_* = \mathbb F_p[v_n^{\pm1}]$ for the coefficient ring, with $|v_n|=2(p^n-1)$. There exist integers $r>0$ and $j$ with $rd=j|v_n|$ such that the suspended composite $f^r\colon\Sigma^{rd}X\to X$ acts on $K(n)_*X$ as multiplication by $v_n^j$. It acts as zero on $K(m)_*X$ for every integer $m\ge 0$ with $m\ne n$, and also on $H_*(X;\mathbb F_p)$, the mod-$p$ homology of $X$. The scalar condition is vacuous if $K(n)_*X=0$.

## Depends on

- [Morava K-theory](morava-k-theory.md)
- [Periodic self-map at a chromatic height](vn-self-map.md)

## Proof depends on

- [Morava K-theory](morava-k-theory.md), for the field Künneth isomorphism and the coefficient ring.

## Proof

Let $R=F(X,X)$ be the ring spectrum of stable endomorphisms of $X$, where $F(-,-)$ denotes the function spectrum. Finite duality and the field Künneth isomorphism identify the homology class of $f$ in $R$ with the induced graded endomorphism of the homology of $X$, for Morava $K$-theory and for mod-$p$ homology. In the proof of Lemma 6, the large-height comparison for the finite ring spectrum $R$ first shows that this class is nilpotent in mod-$p$ homology. After taking a power to kill that class, the same comparison gives zero in $K(m)_*R$ for all sufficiently large $m$. At the finitely many remaining heights other than $n$, the classes are nilpotent by hypothesis. Another power kills them all.

Write $M=K(n)_*X$. Specialize $v_n$ to $1$ in $M$, retaining the grading modulo $|v_n|$. This gives a finite-dimensional $\mathbb F_p$-vector space. The induced automorphism has finite order, so a further power acts as the identity after specialization. Multiply the exponent again if necessary to make the new suspension degree $rd$ a multiple $j|v_n|$. Specialization is injective on each homogeneous component of $M$, since multiplication by $v_n$ identifies the components whose degrees differ by $|v_n|$. Thus the degree-zero endomorphism $v_n^{-j}K(n)_*(f^r)$ is already the identity before specialization.

## Sources

- Jacob Lurie, [*The Periodicity Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture27.pdf), Lecture 27 (2010), Definition 5 and Lemma 6, p. 2, applied to the endomorphism ring spectrum.
