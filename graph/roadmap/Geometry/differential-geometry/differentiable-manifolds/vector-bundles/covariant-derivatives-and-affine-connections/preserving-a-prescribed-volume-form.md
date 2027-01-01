# A torsion-free connection preserving a prescribed volume form

Suppose a smooth $n$-manifold $M$, $n\ge1$, carries a nowhere-vanishing smooth $n$-form $\omega$ and a torsion-free connection $\nabla$ on $TM$. The induced covariant derivative on top forms determines a one-form $\lambda$ by $\nabla_X\omega=\lambda(X)\omega$. Define a correction to the connection by

$$
\widehat\nabla_XY=\nabla_XY+\frac{\lambda(X)Y+\lambda(Y)X}{n+1}.
$$

Then $\widehat\nabla$ is torsion-free and $\widehat\nabla_X\omega=0$ for every vector field $X$. Among the connections obtained by adding $\beta(X)Y+\beta(Y)X$ to $\nabla_XY$, where $\beta$ is a one-form, it is the only one that preserves $\omega$.

## Depends on

- [Covariant derivative on a vector bundle](covariant-derivative/covariant-derivative-on-a-vector-bundle.md)
- [Real differential forms up to a smooth boundary](../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/real-differential-forms-up-to-a-smooth-boundary.md)
- [The pointwise torsion tensor](torsion-of-a-tangent-connection/torsion-tensor.md)

## Proof depends on

- [The bracket criterion for zero torsion](torsion-of-a-tangent-connection/torsion-free-bracket-criterion.md)

## Expansion

A good expansion of this node states:

- the covariant derivative that a connection on $TM$ induces on differential forms, $(\nabla_X\beta)(X_1,\dots,X_k)=X\big(\beta(X_1,\dots,X_k)\big)-\sum_{i=1}^k\beta(X_1,\dots,\nabla_XX_i,\dots,X_k)$, and, for a nowhere-vanishing smooth $n$-form $\omega$, the one-form $\lambda$ with $\nabla_X\omega=\lambda(X)\omega$;
- that adding a smooth $(2,1)$-tensor field to a connection on $TM$ gives a connection, and that adding a symmetric one keeps a torsion-free connection torsion-free;
- for an endomorphism $A$ of an $n$-dimensional real vector space $V$ and an alternating $n$-linear form $\Omega$ on $V$, the identity $\sum_{i=1}^n\Omega(v_1,\dots,Av_i,\dots,v_n)=(\operatorname{tr}A)\,\Omega(v_1,\dots,v_n)$ for all $v_1,\dots,v_n\in V$.

## Sources

- Matthias Hammerl, Katja Sagerschnig, Josef Šilhan, Arman Taghavi-Chabert and Vojtěch Žádník, [*Conformal Patterson–Walker metrics*](https://www.fuw.edu.pl/~ataghavi/assets/pdf/Hammerl_et_al-2019.pdf#page=9), *Asian Journal of Mathematics* 23 (2019), §3.1, p. 711, (22)–(24) and the sentence following (24). The authors give the projective change, its action on a fixed volume form and the unique choice that makes the form parallel.
- Frédéric Paulin, *Groupes et géométries*, Paris-Saclay / Institut Polytechnique de Paris, 2026–27, E.44(2), (3), (5), pp. 224–225, and solution, pp. 231–232 (not read; unverified).
