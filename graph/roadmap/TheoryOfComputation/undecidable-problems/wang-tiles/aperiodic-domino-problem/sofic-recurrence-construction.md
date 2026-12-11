# The three-dimensional sofic construction for State Recurrence

Given a nondeterministic Turing machine $M$ and a designated state $q_0$, Callard and Hellouin de Menibus use two effective plane subshifts. Each has the state and arrow layers of the Toeplitz coding of a run of $M$. In each plane, only a column carrying $q_0$ and the arrow for that plane may contain marked cells. In such a column of finite level $\ell$, a cell is marked every $2^\ell$ positions; in one of infinite level there is at most one marked cell.

The two planes are lifted to three dimensions in different directions: marks in one become lines parallel to $(0,1,0)$, marks in the other become lines parallel to $(0,0,1)$. The subshift $Y_3$ keeps both line layers and requires the state and arrow layers to agree.

## Expansion

Separate the two effective plane subshifts, the sofic presentation obtained by lifting and matching their common layers, and the periods broken by the resulting slices (Claim 15). The single possible position of infinite level can break periods in one of the two line directions, but not both.

## Depends on

- [State Recurrence on the empty input](state-recurrence.md)
- [Toeplitz coding of the state sequences](toeplitz-encoding-of-runs.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

- [Toeplitz coding of runs and effectivity of the state-sequence subshift](toeplitz-encoding-of-runs.md)
- [The one-dimension-higher lift of an effective subshift is sofic](sofic-lift-of-effective-subshifts.md)

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §§3.1–3.2, Lemma 14, the two effective plane subshifts, the definition of $Y_3$, and Claim 15, pp. 19:6–19:8.
