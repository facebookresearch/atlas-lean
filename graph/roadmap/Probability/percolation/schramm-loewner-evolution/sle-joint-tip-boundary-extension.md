# Joint continuity of the inverse map at the SLE tip away from eight

Let $\mathbb H$ be the open upper half-plane and fix $\kappa\in[0,\infty)\setminus\{8\}$. For chordal $\mathrm{SLE}_\kappa$ in $\mathbb H$ driven by $W_t=\sqrt{\kappa}B_t$, where $B$ is standard real Brownian motion started at zero, let $f_t$ be the inverse of the Loewner map with coefficient $2$ in the Loewner equation. Write $\widehat f_t(z)=f_t(W_t+z)$ for $z\in\mathbb H$. Define $F(y,t)=\widehat f_t(iy)$ for $y>0$ and $t\ge 0$.

Almost surely, $F$ extends continuously to the entire product $[0,\infty)\times[0,\infty)$, with values in $\overline{\mathbb H}$. In particular the extension gives the vertical boundary limits at all times on a single event of probability one.

## Depends on

- [Chordal Schramm–Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-chordal-sle.md)

## Proof depends on

- [Local existence and uniqueness for the chordal Loewner equation](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/loewner-local-exists-unique.md) — for backward flow and comparisons between nearby times.
- The backward-flow derivative moment identity and the fixed-time inverse-derivative tail bound (Rohde–Schramm, Theorem 3.2 and Corollary 3.5).
- Brownian scaling and the strong Markov property for the reversed-increment partition, Koebe distortion, and the first Borel–Cantelli lemma.

## Proof outline

For $\kappa=0$ the centered inverse map satisfies $F(y,t)=i\sqrt{y^2+4t}$. For $\kappa>0$, the time-reversed flow and its derivative moment identity yield the fixed-time tail bound. Choose $b=(\kappa+8)/(4\kappa)$, let $a=2b+\kappa b(1-b)/2$, and put

$$
\lambda=4b+\kappa b(1-2b)/2=2+\frac{(\kappa-8)^2}{16\kappa}.
$$

Thus $\lambda>2$. Work first on the time interval $[0,1]$. For each integer $j\ge 1$ and $0\le k<2^{2j}$, use the rectangle $R_{j,k}=[2^{-j-1},2^{-j}]\times[k2^{-2j},(k+1)2^{-2j}]$ in height and time. Subdivide its time interval backward whenever the driver moves by $2^{-j}$ from the last subdivision point. The number of pieces has a geometric tail. At the subdivision points, the reversed-increment Markov argument controls the centered inverse derivative by the fixed-time tail estimate, uniformly in the rectangle. The Loewner equation and Koebe distortion then bound the image diameter by a sum of inverse-derivative bounds at height $2^{-j}$, each multiplied by a constant times $2^{-j}$.

For $0<\sigma<(\lambda-2)/\max\{a,\lambda\}$, the probability that the image diameter exceeds $2^{-j\sigma}$ is bounded by $C2^{-j(2+\varepsilon)}$ for some constants $C,\varepsilon>0$ independent of $j,k$. This is summable over the $2^{2j}$ time intervals at each level and then over $j$. Borel–Cantelli and chaining across neighboring rectangles give a jointly continuous extension at height zero. Scaling and a countable exhaustion by compact time intervals give the claimed event on the whole product.

## Sources

- S. Rohde and O. Schramm, *Basic properties of SLE*, Ann. of Math. 161 (2005), 883–924, [published text](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p07.pdf), §§2.1 and 3, Theorem 3.2 (p. 890), Corollary 3.5 (pp. 894–895), and Theorem 3.6, especially (3.19)–(3.24) (pp. 895–898).
