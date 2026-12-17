# Bending bounds the angle between two forward tangents

Let $L>0$ and let $c:[0,L]\to\mathbb R^3$ be a smooth unit-speed arc, so $\|c'(u)\|=1$ for every $u$. For every $0\le s\le t\le L$, the angle in $[0,\pi]$ between the forward tangents $c'(s)$ and $c'(t)$ is at most the unsigned total bending of $c$ on $[s,t]$:

$$
\arccos\langle c'(s),c'(t)\rangle\le\int_s^t\|c''(u)\|\,du.
$$

## Depends on

- [Bending along arcs and across joints](joints.md)

## Proof depends on

- [A spherical path bounds the angle between its endpoints](spherical-endpoint-angle-bound.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, What is differential geometry? Curves and surfaces, arXiv:2012.11814v7 (2025), §3G, proof of Lemma 3.19, inequality ➐ and the subsequent tangent-length integral, pp. 36–37.
