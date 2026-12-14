# Weak convergence from moment generating functions

Let $Y_n, Y$ be real random variables and write $M_n(s) = \mathbb E\, e^{sY_n}$ and $M(s) = \mathbb E\, e^{sY}$. Suppose every transform is finite on $[-a, a]$ for some $a > 0$. If $M_n(s) \to M(s)$ for each real $s$ in this interval, then $Y_n$ tends in distribution to $Y$: the distribution functions converge at every continuity point of the distribution function of $Y$.

## Depends on

- [Convergence in distribution through bounded continuous functions](../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Convergent moment generating functions converge on a strip](complex-mgf-convergence-on-a-strip.md)
- [The complex moment generating function is analytic on a strip](complex-mgf-analytic-on-a-strip.md)
- [Identity theorem for analytic functions](../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Lévy's continuity theorem](../levy-continuity-theorem/levy-continuity-of-char-fun.md)
- [Characteristic functions determine finite measures](../characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)

## Proof outline

With $\alpha_1 = a$ and $\alpha_2 = a/2$, the complex transforms $\mathbb E\, e^{sY_n}$ converge, uniformly on bounded closed subsets of the strip $|\operatorname{Re} s| < a/2$, to an analytic function $\varphi^*$ equal to $M$ on $(-a/2, a/2)$. The complex transform of $Y$ is analytic on $|\operatorname{Re} s| < a$ and equals $M$ on that interval too, so it equals $\varphi^*$ on the strip. At $s = it$ this gives $\mathbb E\, e^{itY_n} \to \mathbb E\, e^{itY}$ for every real $t$. The limit is a characteristic function, continuous at $0$, so the laws of the $Y_n$ converge weakly to a law with that characteristic function, which is the law of $Y$; weak convergence gives the convergence of the distribution functions at the continuity points.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [PDF](https://ac.cs.princeton.edu/home/AC.pdf): §IX.4.2, Theorem IX.4, the part on Laplace transforms, p. 640, and the definition of the Laplace transform, p. 639; Appendix C.5, Definition C.1 (convergence in law), p. 776.
- J. H. Curtiss, "A note on the theory of moment generating functions", *The Annals of Mathematical Statistics* 13(4) (1942), 430–433, [doi:10.1214/aoms/1177731541](https://doi.org/10.1214/aoms/1177731541): the proof of Theorem 3, pp. 432–433, which bounds the complex transforms on a strip and takes their limit by Vitali's theorem, and the argument for Theorem 1, p. 431, which carries equality on a real interval to the strip and so to the characteristic functions on the imaginary axis.
