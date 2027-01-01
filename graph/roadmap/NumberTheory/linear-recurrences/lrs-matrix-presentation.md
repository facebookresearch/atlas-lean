# Matrix presentations of integer linear recurrence sequences

Let $(u_n)_{n\ge 0}$ be an [integer linear recurrence sequence](recurrence-theory/c-finite-sequences/presented-integer-linear-recurrence.md).
A **matrix presentation** of this sequence consists of a positive integer $d$, a matrix $M\in\mathbb Z^{d\times d}$
and column vectors $s,e\in\mathbb Z^d$ such that

$$
u_n=e^{\mathsf T}M^n s\qquad(n\ge 0).
$$

Here $s$ is the initial state, $M^n s$ is the state after $n$ steps and $e^{\mathsf T}$ is the linear observation.
For the passage between the two presentations, see the [companion-matrix correspondence](remaining-clauses-of-linear-recurrence-sequences-as-observed.md).

## Depends on

- [Presented integer linear recurrence sequences](recurrence-theory/c-finite-sequences/presented-integer-linear-recurrence.md)

## Proof depends on

None. This is a definition.

## Sources

- T. Karimov, E. Kelmendi, J. Nieuwveld, J. Ouaknine and J. Worrell,
  [*The Power of Positivity*](https://people.mpi-sws.org/~joel/publications/power-positivity23.pdf),
  LICS 2023, §I, p. 1 (orbit from an initial state), and §II-A, pp. 2–3, equation (2) with $R=\mathbb Z$.
