# Fredholm determinant formula for gap probabilities of determinantal point processes

For a locally trace-class determinantal point process $\Xi$ with kernel $K$ and any relatively compact Borel set $B \subset E$, the emptiness probability equals the Fredholm determinant $\mathbb{P}(\Xi(B) = 0) = \det(I - \mathcal{K}_B)$.

Let $\Xi$ be a determinantal point process on $(E, \mu)$ associated with a locally trace-class integral operator $\mathcal{K}$ satisfying $0 \le \mathcal{K} \le I$. For any Borel set $B \subset E$ such that the restricted operator $\mathcal{K}_B = \mathbf{1}_B \mathcal{K} \mathbf{1}_B$ on $L^2(E, \mu)$ is trace-class (in particular, any bounded Borel set $B$), the **gap probability** that $\Xi$ places no points in $B$ is given by the Fredholm determinant

$$
\mathbb{P}\bigl(\Xi(B) = 0\bigr) = \det(I - \mathcal{K}_B) = 1 + \sum_{k=1}^{\infty} \frac{(-1)^k}{k!} \int_{B^k} \det\bigl[K(x_i, x_j)\bigr]_{i,j=1}^k\, d\mu(x_1) \cdots d\mu(x_k),
$$

where the series converges absolutely. More generally, for any bounded measurable $g : E \to [0, 1]$ supported on $B$, the Laplace functional obeys

$$
\mathbb{E}\left[\prod_{x \in \Xi} (1 - g(x))\right] = \det\bigl(I - \sqrt{g}\,\mathcal{K}\sqrt{g}\bigr).
$$

## Depends on

- [Continuum determinantal point process](continuum-determinantal-point-process.md)

## Proof depends on

- [Continuum determinantal point process](continuum-determinantal-point-process.md)

## Sources

- J. B. Hough, M. Krishnapur, Y. Peres, and B. Virág, *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, University Lecture Series 51, American Mathematical Society (2009), [AMS](https://doi.org/10.1090/ulect/051), Chapter 4, Section 4.2, Proposition 4.2.15.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.2, Lemma 4.2.16 (with all $z_\ell = 0$; for the GUE kernel, Chapter 3, Section 3.2, Lemma 3.2.4).
