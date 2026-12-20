# The three-dimensional sofic construction for State Recurrence

Given a nondeterministic Turing machine $M$ and a designated state $q_0$, Callard and Hellouin de Menibus use two effective plane subshifts. Each has the state and arrow layers of the Toeplitz coding of a run of $M$. In each plane, only a column carrying $q_0$ and the arrow for that plane may contain marked cells. In such a column of finite level $\ell$, a cell is marked every $2^\ell$ positions; in one of infinite level there is at most one marked cell.

The two planes are lifted to three dimensions in different directions: marks in one become lines parallel to $(0,1,0)$, marks in the other become lines parallel to $(0,0,1)$. The subshift $Y_3$ keeps both line layers and requires the state and arrow layers to agree.

## Expansion

For the many-one reduction, give a single algorithm that takes the finite description of $(M,q_0)$ and outputs a finite alphabet $B$, a finite list $\mathcal F$ of forbidden $\mathbb Z^3$ patterns over $B$, and a letter-to-letter map $\pi$ such that $\pi(X_{\mathcal F})=Y_3$. The input to the constructive lift simulation of Aubrun and Sablik is a machine enumerating forbidden patterns: obtain such a machine for each plane from $(M,q_0)$. Use the two simulated lifts in their respective coordinate directions, take their product, require the visible state and arrow to agree at each site, and project to the common state and arrow and the two line layers. Existence of some sofic presentation for each input does not by itself give this algorithm.

Separately, give the periods broken by the resulting slices (Claim 15). The single possible position of infinite level can break periods in one of the two line directions, but not both.

## Depends on

- [State Recurrence on the empty input](state-recurrence.md)
- [Toeplitz coding of the state sequences](toeplitz-encoding-of-runs.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

- [Toeplitz coding of runs and effectivity of the state-sequence subshift](toeplitz-encoding-of-runs.md)
- [The one-dimension-higher lift of an effective subshift is sofic](sofic-lift-of-effective-subshifts.md)

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §3 (the many-one reduction), §§3.1–3.2, Lemma 14, the two effective plane subshifts, the product and projection defining $Y_3$, and Claim 15, pp. 19:5–19:8.
- Nathalie Aubrun and Mathieu Sablik, [*Simulation of Effective Subshifts by Two-dimensional Subshifts of Finite Type*](https://doi.org/10.1007/s10440-013-9808-5), *Acta Applicandae Mathematicae* 126 (2013), 35–63. In [the authors' version](https://arxiv.org/abs/1602.06095v1), Theorem 3.1 states the dimension bound; §§3.4 and 3.6–3.7 give the forbidden-pattern enumerator, the machine-dependent local rules and the projection to the first layer. The construction is detailed for one input dimension; the theorem is stated in every dimension.
