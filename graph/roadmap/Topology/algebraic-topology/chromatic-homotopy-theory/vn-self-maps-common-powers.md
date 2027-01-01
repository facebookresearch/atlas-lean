# Periodic self-maps at the same height have common powers

Fix a prime $p$ and an integer $n\ge 1$. Let $X$ be a finite $p$-local spectrum of type at least $n$. If $f\colon\Sigma^aX\to X$ and $g\colon\Sigma^bX\to X$ are $v_n$ self-maps with $a,b>0$, there are positive integers $r,s$ such that $ra=sb$ and

$$
f^r\simeq g^s\colon\Sigma^{ra}X\to X.
$$

Here powers are suspended composites, and equality is up to stable homotopy.

## Depends on

- [Chromatic type](chromatic-type.md)
- [Periodic self-map at a chromatic height](vn-self-map.md)

## Proof depends on

- [Normalizing a periodic self-map](vn-self-map-normalization.md)
- [The nilpotence theorem](nilpotence-theorem.md), applied to differences of homogeneous elements in finite endomorphism ring spectra.

## Proof

Use the following binomial observation: if two commuting elements of a $\mathbb Z_{(p)}$-algebra differ by a nilpotent element $\delta$ annihilated by a power of $p$, then their $p^k$-th powers agree for all sufficiently large $k$. Indeed, only finitely many positive powers $\delta^i$ can survive in the binomial expansion, and for each such $i$, the coefficient $\binom{p^k}{i}$ is divisible by arbitrarily large powers of $p$ as $k$ increases.

Normalize $f$ and $g$ and then take powers to a common degree $d$, divisible by $|v_n|=2(p^n-1)$. They give elements $x,y\in\pi_dR$, where $R=F(X,X)$ is the endomorphism ring spectrum. Both have image $v_n^{d/|v_n|}$ times the unit at height $n$ and zero at other heights and in mod-$p$ homology. Both $R$ and its endomorphism ring spectrum $F(R,R)$ are rationally trivial because $X$ is of positive type. Their homotopy groups are therefore $p$-power torsion.

Left and right multiplication by $x$ on $R$ are commuting elements of degree $d$ in $\pi_*F(R,R)$; there is no sign because $d$ is even. They induce the same maps in Morava $K$-homology: both are zero away from height $n$, and at height $n$ they are the same scalar action. For this last comparison, the coefficient $v_n$ comes from $\pi_*MU_{(p)}$, the homotopy of $p$-local complex bordism, and acts centrally in the $MU_{(p)}$-module formulation of $K(n)$ used in Lemma 8. The two multiplication maps also vanish on mod-$p$ homology. Finite duality identifies these induced maps with the corresponding homology classes in $F(R,R)$, so the nilpotence theorem makes their difference nilpotent. The binomial observation now makes left and right multiplication agree after taking a $p$-power. Thus that power of $x$ is central in $\pi_*R$, and the same argument applies to $y$.

Take the same sufficiently large $p$-power of both $x$ and $y$, so that they commute and still have identical images in homology. Their difference is again nilpotent by the nilpotence theorem and is killed by a power of $p$. The binomial observation then gives equality after one more common $p$-power. Translating back to self-maps gives the asserted homotopy in a common degree.

## Sources

- Jacob Lurie, [*The Periodicity Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture27.pdf), Lecture 27 (2010), Lemmas 7–8, p. 2, and Lemma 9, p. 3.
