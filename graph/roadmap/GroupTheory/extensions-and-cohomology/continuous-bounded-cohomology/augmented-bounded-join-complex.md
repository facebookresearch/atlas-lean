# Augmented bounded cochain complex of a finite join

Let $r\ge 1$ be an integer, let $(B_i,\mu_i)$ for $1\le i\le r$ be standard probability spaces, and let $V=E^*$ for a separable Banach space $E$. For $I\subseteq\{1,\ldots,r\}$, write $B_I=\prod_{i\in I}B_i$ with the product probability measure, with $B_\varnothing$ a single point of mass one. Write $L^\infty_{w^*}(B_I;V)$ for the space of essentially norm-bounded maps $B_I\to V$ modulo equality almost everywhere, measurable after pairing with each element of $E$, with the essential supremum norm. In degree $-1\le p\le r-1$, the augmented bounded join complex has cochain space $C^p=\prod_{|I|=p+1}L^\infty_{w^*}(B_I;V)$, with the maximum of the component norms. In particular, $C^{-1}$ identifies with $V$. For $0\le p\le r-1$ and $I=\{i_0<\cdots<i_p\}$, let $\pi_{I,j}:B_I\to B_{I\setminus\{i_j\}}$ delete the coordinate indexed by $i_j$. The differential $d_p:C^{p-1}\to C^p$ is given by

$$
(d_p f)_I=\sum_{j=0}^{p}(-1)^j f_{I\setminus\{i_j\}}\circ\pi_{I,j}.
$$

Thus $d_0$ sends a vector to the family of constant functions with that value.

## Depends on

None.

## Proof depends on

None.

## Sources

- Nicolas Monod, "On the bounded cohomology of semi-simple groups, S-arithmetic groups and products", J. Reine Angew. Math. 640 (2010), 167–202, doi:10.1515/CRELLE.2010.024, arXiv:0710.5361v1, §5.A, construction preceding Remark 5.1.
