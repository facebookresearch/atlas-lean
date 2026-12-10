# A four-dimensional motion of planar centers

Suppose $q=(q_i)_{i=1}^N$ is an endpoint contraction of $p=(p_i)_{i=1}^N$ in the plane. Regard the plane as $\mathbb R^2\times\{0\}$ in $\mathbb R^4$. Put $m_i=(p_i+q_i)/2$ and $d_i=(p_i-q_i)/2$. The paths

$$
x_i(t)=\bigl(m_i+\cos(\pi t)d_i,\ \sin(\pi t)d_i\bigr),\qquad 0\leq t\leq1,
$$

are analytic, join $(p_i,0)$ to $(q_i,0)$, and make every pairwise distance nonincreasing. They need not stay in the original plane.

## Depends on

- [Endpoint contractions of labeled centers](endpoint-contractions-of-labeled-centers.md): the distances at the two ends are ordered pair by pair.

## Proof depends on

For a pair $i,j$ put $A=\|p_i-p_j\|^2$ and $B=\|q_i-q_j\|^2$. Expanding the squared distance in the two orthogonal factors gives $(A+B+(A-B)\cos(\pi t))/2$. Since $A\geq B$ and the cosine decreases from $1$ to $-1$ on this parameter interval, the squared distance, and hence the distance, is nonincreasing.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://doi.org/10.1515/crll.2002.101), §2, Lemma 1 and formula (3), specialized to planar endpoints.
