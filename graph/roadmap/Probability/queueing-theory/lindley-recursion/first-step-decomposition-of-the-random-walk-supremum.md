# First-step decomposition of the random-walk supremum

Let $X_1,X_2,\ldots$ be i.i.d. real random variables on a probability space. With the empty sum equal to zero, let

$$
M=\sup_{k\ge0}\sum_{j=1}^{k}X_j,
\qquad
M^{(1)}=\sup_{k\ge0}\sum_{j=2}^{k+1}X_j.
$$

If $M$ is almost surely finite, then $M^{(1)}$ is almost surely finite with the same distribution as $M$, is independent of $X_1$, and

$$
M=\max\{0,X_1+M^{(1)}\}\qquad\text{almost surely}.
$$

## Depends on

- [Partial sums of a random walk](../../random-walks/drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Suprema of sequences of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Shift invariance of the i.i.d. product measure](../../random-walks/drift-and-oscillation-of-random-walks/map-shift-seq-infinite-pi.md)
- [Independent π-systems generate independent σ-algebras, for any index set](../../foundations/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)
- [Maximum of the score walk](../../random-walks/maximal-segment-score-of-a-random-sequence/walk-max.md)

## Expansion

State and link the independence of the first coordinate from the σ-algebra of the entire remaining sequence, using independence on finite cylinders, and the equality of the two sequence laws after shifting. State and link the countable-supremum step from the finite first-step maximum identity; include the empty prefix and the almost-sure finiteness convention. These are the single-branch prerequisites of Jelenković–Olvera-Cravioto, §3, Eqs. (8)–(9) and the independent-subtree identity following (9), p. 7 of the authors' version.

## Sources

- P. R. Jelenković and M. Olvera-Cravioto, [*Maximums on trees*](https://doi.org/10.1016/j.spa.2014.09.004), *Stochastic Processes and their Applications* 125(1) (2015), 217–232, [authors' version](https://www.ee.columbia.edu/~predrag/mypub/MaxWBP_10Sep14.pdf). §1, Eqs. (2)–(3) and the single-branch zero-barrier identification, pp. 2–3; §2, the independent node weights and their path products, pp. 5–6; §3, Eqs. (7)–(9) and the pathwise independent-subtree identity just after (9), pp. 6–7. The identity precedes the extra moment assumptions of Lemma 3.1; in the single-branch case the child subtree is the shifted walk.
