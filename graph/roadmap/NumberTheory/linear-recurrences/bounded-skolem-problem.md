# The bounded Skolem problem

The input is a [presentation of an integer linear recurrence sequence](recurrence-theory/c-finite-sequences/presented-integer-linear-recurrence.md)
$(u_n)_{n\ge 0}$ and a horizon $N\in\mathbb N=\{0,1,\ldots\}$. The **bounded Skolem problem** asks whether

$$
\exists n\in\{0,\ldots,N\},\quad u_n=0.
$$

Both endpoints count. In contrast to [the Skolem problem](recurrence-theory/the-skolem-problem.md),
the last index to test is part of the input. For unary and binary horizons with matrix input, see
[bounded-horizon reachability](bounded-horizon-reachability-for-integer-linear-dynamics-is.md).

## Depends on

- [Presented integer linear recurrence sequences](recurrence-theory/c-finite-sequences/presented-integer-linear-recurrence.md)

## Proof depends on

None. This is a definition.

## Sources

- T. Karimov, E. Kelmendi, J. Nieuwveld, J. Ouaknine and J. Worrell,
  [*The Power of Positivity*](https://people.mpi-sws.org/~joel/publications/power-positivity23.pdf),
  LICS 2023, §II-A, p. 2, for the input convention over the integers, allowing arbitrary coefficients.
- P. Bacik, J. Ouaknine and J. Worrell,
  [*On the Complexity of the Skolem Problem at Low Orders*](https://arxiv.org/abs/2507.11234v3),
  SODA 2026, read as arXiv:2507.11234v3, abstract and §1, Problems 1.1–1.2, for the inclusive zero test.
  The abstract takes $N\in\mathbb N$; Problem 1.2 specifies $N>0$. The paper uses binary inputs and
  requires a nonzero coefficient on the oldest term in (1.1).
