# One-sided limits on rational times for a compact Feller process

Let $E$ be a compact metric space and let $X$ be a Markov process whose transition operators on $C(E)$ form a strongly continuous semigroup of positive unital contractions. For its fixed starting law, there is an event of probability one, measurable in the nonnegative rational coordinates of $X$, on which

$$\lim_{\substack{q\downarrow t\\q\in\mathbb Q,\ q>t}}X_q\quad(t\ge0),
\qquad\lim_{\substack{q\uparrow t\\q\in\mathbb Q,\ q<t}}X_q\quad(t>0)$$

exist in $E$ simultaneously at every indicated real time. This statement concerns the rational-time trace; it does not require the given process itself to have càdlàg sample paths.

## Depends on

- [Positive operators on $C(E)$ are given by Markov kernels](exists-markov-kernel-of-positive-operato.md).
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md).

## Proof depends on

- [Discounted resolvents of a Feller process are supermartingales](discounted-resolvent-supermartingale.md).

## Proof

Choose a countable dense set of centers $a$ in $E$ and set $f_a(x)=d(a,x)$. The functions $f_a$ are bounded, continuous, nonnegative and separate points. The countable family $R_nf_a$, for positive integers $n$, also separates points: $nR_nf_a\to f_a$ in supremum norm, by bounding $n\int_0^\infty e^{-nu}(T_uf_a-f_a)\,du$ separately before and after a fixed small time. The resulting continuous map from $E$ into the countable product of real coordinate lines is a homeomorphism onto its compact image.

For each $a,n$, apply Doob's upcrossing inequality to the negative of the bounded supermartingale $e^{-nt}R_nf_a(X_t)$, on increasing finite subsets of the rational times in each integer time horizon. The expected numbers of crossings of each rational band are uniformly bounded, so their supremum is finite almost surely. A bounded real trace without infinitely many crossings of a rational band has both one-sided limits at each interior time, and the appropriate one-sided limit at an endpoint. Intersect the resulting events over the countable choices of $a,n$, horizon, and rational band. This event is measurable in the rational coordinates. The continuous factors $e^{nt}$ preserve the existence of one-sided limits of the coordinate traces on bounded time intervals. Compactness of the image and the inverse homeomorphism then give the one-sided limits in $E$.

## Sources

- Rui Dong, [*Feller Processes and Semigroups*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture27.pdf), Berkeley Stat 205B, Lecture 27 (Spring 2003), Lemmas 27.9 and 27.11 and the proof of Theorem 27.8, pp. 4–6.
- Doob's finite-grid upcrossing bound, as stated in Mathlib's [`MeasureTheory.Submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Martingale/Upcrossing.html#MeasureTheory.Submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part).
