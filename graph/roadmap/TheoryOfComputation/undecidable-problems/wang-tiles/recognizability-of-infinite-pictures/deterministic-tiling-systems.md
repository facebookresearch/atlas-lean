# Deterministic tiling systems on infinite pictures

A tiling system is **deterministic** if, on any given picture, it allows at most one tile covering the origin and satisfies the following local conditions for $i,j\geq0$:

- The states at $(i,j)$, $(i+1,j)$ and $(i,j+1)$ uniquely determine the state at $(i+1,j+1)$.
- On the two borders, the state at $(0,j)$ determines the state at $(0,j+1)$, and the state at $(i,0)$ determines the state at $(i+1,0)$.

## Depends on

- [Runs of tiling systems on infinite pictures](runs-of-tiling-systems.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). §5, definition of determinism immediately before Theorem 5.13 in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
