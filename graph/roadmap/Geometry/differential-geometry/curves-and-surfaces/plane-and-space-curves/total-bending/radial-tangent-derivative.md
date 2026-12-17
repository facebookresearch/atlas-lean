# Derivative of the radial component of the tangent

Let $n\ge 1$ be an integer, $a<b$ be real, $o\in\mathbb R^n$, and $R>0$. Let $c:[a,b]\to\mathbb R^n$ be smooth up to the endpoints, with $\|c'(s)\|=1$ and $\|c(s)-o\|\le R$ throughout the interval, where $\|\cdot\|$ is the Euclidean norm. Write $T=c'$ and $\kappa(s)=\|T'(s)\|$ for the unsigned curvature. With the Euclidean inner product, for every $s\in(a,b)$,

$$
\frac{d}{ds}\langle c(s)-o,T(s)\rangle
=1+\langle c(s)-o,T'(s)\rangle
\ge 1-R\kappa(s).
$$

## Depends on

- [Bending along arcs and across joints](joints.md)

## Proof depends on

None.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7 (2025), §3E, Exercise 3.15(a)–(b), p. 33, and its semisolution, pp. 188–189.
