# Distance from the centre of a normal ball

Let $(M,g)$ be a connected Riemannian manifold with its Levi–Civita connection. For each $p\in M$ there are an open neighbourhood $W$ of $p$ and a number $\epsilon>0$ such that $\exp_p$ maps $B_\epsilon(0)\subset T_pM$ diffeomorphically onto an open normal neighbourhood containing $W$. For $q\in W$, let $v\in B_\epsilon(0)$ satisfy $\exp_p(v)=q$. The radial geodesic $\gamma(t)=\exp_p(tv)$, $0\le t\le1$, is the unique geodesic of length less than $\epsilon$ joining $p$ and $q$ (with this parameter interval).

Every piecewise smooth path $\omega$ from $p$ to $q$ in $M$ has $L(\gamma)\le L(\omega)$, with equality only if their images coincide. In particular $d_g(p,q)=L(\gamma)=\lVert v\rVert_p$, where $d_g$ is the infimum of the lengths of piecewise smooth paths. This comparison is for $q\in W$, not for all endpoints in an arbitrary normal ball.

## Depends on

- [The exponential on its time-one domain](../normal-coordinates/time-one-domain.md)

## Proof depends on

- [The differential at zero and a normal chart](../normal-coordinates/differential-at-zero.md)
- [Gauss’s lemma on the domain of the exponential](radial-gauss-lemma.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, [Proposition 16.5(1),(3), p. 449](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=449), for the neighbourhoods and the short geodesic; p. 447 for its radial length; [Proposition 16.10 and Theorem 16.11, p. 455](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=455), for the comparison with piecewise smooth paths, and Proposition 16.14, p. 457, for the distance.
