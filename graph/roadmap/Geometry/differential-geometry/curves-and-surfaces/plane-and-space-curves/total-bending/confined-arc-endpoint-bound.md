# Endpoint estimate for an arc in a ball

Let $n\ge 1$ be an integer, $L,R>0$, and $o\in\mathbb R^n$. Suppose $c:[0,L]\to\mathbb R^n$ is smooth up to the endpoints, $\|c'(s)\|=1$, and $\|c(s)-o\|\le R$ for every $s\in[0,L]$. The norm and inner product are Euclidean. Write $T=c'$ for the forward unit tangent and $\Phi(c)=\int_0^L\|T'(s)\|\,ds$ for the unsigned total curvature of the arc, with no endpoint turn added. Its length is $L$, and

$$
L-R\Phi(c)\le \langle c(L)-o,T(L)\rangle-\langle c(0)-o,T(0)\rangle.
$$

## Depends on

- [Bending along arcs and across joints](joints.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Derivative of the radial component of the tangent](radial-tangent-derivative.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7 (2025), §3E, Exercise 3.15(b)–(c), p. 33, and its semisolution, pp. 188–189, before the endpoint cancellation.
