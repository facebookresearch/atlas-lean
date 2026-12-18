# Reproduction by convolution in a finite-dimensional compact-type sum

Let $G$ be a connected unimodular real Lie group with compact subgroup $K$, and let $V$ be a finite-dimensional complex vector space. For $f\in C^\infty(G,V)$, let $W$ be the closure of the complex linear span of its right translates $r(y)f(x)=f(xy)$, in the topology of uniform convergence on compact sets of functions and all their derivatives in local coordinates. For each isomorphism class $\tau$ of finite-dimensional irreducible continuous complex representations of $K$, let $d_\tau$ and $\chi_\tau$ be its dimension and character, and set $E_\tau w=d_\tau\int_K\overline{\chi_\tau(k)}r(k)w\,dk$ for $w\in W$, with $dk$ the Haar probability measure. Suppose there is a finite set $F$ of such classes for which $W_F=\sum_{\tau\in F}E_\tau W$ is finite-dimensional and contains $f$. For every neighborhood $U$ of the identity in $G$, there exists a smooth complex-valued function $\alpha$ on $G$ with compact support contained in $U$, invariant under conjugation by $K$, such that

$$
f(x)=\int_G f(xh^{-1})\alpha(h)\,dh\qquad (x\in G),
$$

where $dh$ is a fixed Haar measure on $G$.

## Depends on

- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md)

## Proof depends on

None.

## Sources

- Harish-Chandra, "Discrete series for semisimple Lie groups. II. Explicit determination of the characters", Acta Mathematica 116 (1966), 1–111, doi:10.1007/BF02392813, §2, Lemma 3, and §8, proof of Theorem 1, p. 19, the final argument starting with finite-dimensionality of the chosen sum of compact types.
