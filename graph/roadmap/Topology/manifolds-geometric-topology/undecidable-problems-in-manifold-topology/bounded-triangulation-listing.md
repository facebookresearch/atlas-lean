# Computationally ergodic moves give a bounded triangulation list

Fix a triangulation $T_0$ of a piecewise-linear manifold $M$, and let $N_0$ be its size. Suppose a finite set of elementary moves on the triangulations of $M$ is computationally ergodic with bound $r$. For each nonnegative integer $N$, generate all chains from $T_0$ of length at most $r(\max\{N,N_0\})$, including the chain of length zero, without restricting the sizes of intermediate triangulations. Keeping only endpoints of size at most $N$ gives a terminating algorithm whose output contains at least one representative of every simplicial isomorphism class of triangulations of $M$ of size at most $N$, and no other classes. Repeated representatives are allowed.

## Depends on

- [Computational ergodicity of triangulation moves](computational-ergodicity-of-moves.md)

## Proof depends on

None.

## Sources

- A. Nabutovsky and R. Ben-Av, "Noncomputability arising in dynamical triangulation model of four-dimensional quantum gravity", Communications in Mathematical Physics 157(1):93–98 (1993), doi:10.1007/BF02098020; arXiv:hep-lat/9208014v1, p. 3, proof of Proposition 1, bounded-listing step.
