# The Beltrami–Klein model of hyperbolic space

The Beltrami–Klein (projective) model of hyperbolic $n$-space is the open Euclidean unit ball $\mathbb{B}^n \subset \mathbb{R}^n$ with the Cayley–Klein metric, half the logarithm of a cross-ratio of a chord's endpoints; its geodesics are the straight Euclidean chords of the ball.

Let $n \ge 1$, let $\langle \cdot, \cdot \rangle$ and $\|\cdot\|$ be the Euclidean inner product and norm on $\mathbb{R}^n$, and let $\mathbb{B}^n = \{x \in \mathbb{R}^n : \|x\| < 1\}$ be the open unit ball, with boundary sphere $S^{n-1} = \{x : \|x\| = 1\}$. For distinct $x, y \in \mathbb{B}^n$, the affine line through $x$ and $y$ meets $S^{n-1}$ in exactly two points; call them $a$ and $b$, labelled so that $a, x, y, b$ occur in this order along the line. The **Cayley–Klein distance** is

$$d_K(x, y) = \frac{1}{2} \log \frac{\|x - b\| \, \|y - a\|}{\|x - a\| \, \|y - b\|}$$

for $x \ne y$, and $d_K(x, x) = 0$. The ratio is a cross-ratio of the four collinear points $a, x, y, b$, and it is strictly greater than $1$ when $x \ne y$. The **Beltrami–Klein model** of hyperbolic $n$-space is the pair $(\mathbb{B}^n, d_K)$. It has the following properties.

1. **Closed form.** For all $x, y \in \mathbb{B}^n$, $\cosh d_K(x, y) = (1 - \langle x, y \rangle) / \sqrt{(1 - \|x\|^2)(1 - \|y\|^2)}$. In particular $d_K(0, y) = \operatorname{artanh} \|y\|$.
2. **Metric.** $d_K$ is a metric on $\mathbb{B}^n$, and it induces the Euclidean topology of $\mathbb{B}^n$.
3. **Geodesics.** For distinct $x, y \in \mathbb{B}^n$, the Euclidean segment $[x, y]$ is the image of the unique isometric embedding $c : [0, d_K(x, y)] \to \mathbb{B}^n$ with $c(0) = x$ and $c(d_K(x, y)) = y$. The images of the isometric embeddings $\mathbb{R} \to \mathbb{B}^n$ (the geodesic lines) are exactly the open chords $L \cap \mathbb{B}^n$, where $L$ ranges over the affine lines of $\mathbb{R}^n$ that meet $\mathbb{B}^n$.

## Remarks

The metric $d_K$ is the distance function of the Riemannian metric

$$ds^2 = \frac{\|dx\|^2}{1 - \|x\|^2} + \frac{\langle x, dx \rangle^2}{(1 - \|x\|^2)^2}$$

on $\mathbb{B}^n$, which has constant sectional curvature $-1$ when $n \ge 2$.

Unlike the Poincaré ball, the Beltrami–Klein model is not conformal: for $n \ge 2$, Euclidean angles at points other than the centre differ in general from hyperbolic angles.

## Depends on

None.

## Proof depends on

- [The hyperboloid model of hyperbolic `n`-space](../hyperbolic-space/hyperboloid-model/hyperboloid.md)
- [Cosh dist](../hyperbolic-space/hyperboloid-model/cosh-dist.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §2.5 (Beltrami's projective representation of the hyperbolic plane, with straight-line geodesics) and §18.4 (the hyperboloid in Minkowski space).
- E. Beltrami, "Saggio di interpretazione della geometria non-euclidea", *Giornale di Matematiche* 6 (1868), 284–312.
- F. Klein, "Ueber die sogenannte Nicht-Euklidische Geometrie", *Mathematische Annalen* 4 (1871), 573–625.
- R. Benedetti and C. Petronio, *Lectures on Hyperbolic Geometry*, Universitext, Springer, 1992, Chapter A (the hyperboloid, Klein, Poincaré disc and half-space models and the isometries between them).
- J. W. Cannon, W. J. Floyd, R. Kenyon and W. R. Parry, "Hyperbolic geometry", in *Flavors of Geometry*, MSRI Publications 31, Cambridge University Press, 1997, 59–115 (the five models of hyperbolic space, including the Klein model).
