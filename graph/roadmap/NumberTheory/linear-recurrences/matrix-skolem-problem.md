# The matrix Skolem problem

In the matrix form of [the Skolem problem](recurrence-theory/the-skolem-problem.md), the input is a
[matrix presentation](lrs-matrix-presentation.md): a square integer matrix $M$ of dimension $d\ge 1$
and integer column vectors $s,e\in\mathbb Z^d$. The question is whether the observation ever vanishes:

$$
\exists n\in\{0,1,\ldots\},\quad e^{\mathsf T}M^n s=0.
$$

The test includes the initial state and concerns the scalar observation, not the entire state vector.

## Depends on

- [Matrix presentations of integer linear recurrence sequences](lrs-matrix-presentation.md)

## Proof depends on

None. This is a definition.

## Sources

- T. Karimov, E. Kelmendi, J. Nieuwveld, J. Ouaknine and J. Worrell,
  [*The Power of Positivity*](https://people.mpi-sws.org/~joel/publications/power-positivity23.pdf),
  LICS 2023, §I, pp. 1–2 (orbit and Skolem question), and §II-A, equation (2), p. 3 (scalar observation over $R=\mathbb Z$).
