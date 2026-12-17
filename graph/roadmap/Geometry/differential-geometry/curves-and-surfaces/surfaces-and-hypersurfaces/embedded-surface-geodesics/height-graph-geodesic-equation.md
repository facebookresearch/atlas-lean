# The geodesic equation on a height graph

Let $U\subset\mathbb R^2$ be open, let $f:U\to\mathbb R$ be smooth, and let $I\subset\mathbb R$ be a nonempty open interval. For a smooth map $u:I\to U$, set $z=f\circ u$ and $c(t)=(u(t),z(t))$. Write $\nabla f$ for the Euclidean gradient and $D^2f(x)[v,w]$ for the Hessian of $f$ at $x$ applied to vectors $v,w\in\mathbb R^2$.

The curve $c$ is an affinely parametrized geodesic of the graph $\{(x,f(x)):x\in U\}$ if and only if $u''=-z''\nabla f(u)$ at every time. Equivalently, its horizontal projection satisfies

$$
(1+|\nabla f(u)|^2)u''=-D^2f(u)[u',u']\,\nabla f(u)
$$

throughout $I$. In that case the vertical acceleration is

$$
z''=\frac{D^2f(u)[u',u']}{1+|\nabla f(u)|^2}.
$$

## Depends on

- [Testing acceleration in the tangent plane](tangent-acceleration.md)

## Proof depends on

None.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv:2012.11814v7 (2025), §15B, Lemma 15.7, p. 125.
