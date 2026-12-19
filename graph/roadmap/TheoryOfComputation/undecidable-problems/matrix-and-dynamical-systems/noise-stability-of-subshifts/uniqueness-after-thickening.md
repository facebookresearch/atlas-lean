# Uniqueness of the infinite clear cluster after thickening

Let $\nu$ be a translation-invariant probability law on site markings $b\in\{0,1\}^{\mathbb Z^d}$, with $d\geq2$. Suppose the **original** law $\nu$ has finite energy: for every event $E$ of positive probability, every finite set of sites $K$, and every assignment $w:K\to\{0,1\}$, the event obtained by overwriting the sites in $K$ with $w$ in every configuration in $E$ also has positive probability.

Fix an integer $n\geq0$. A site $z$ is clear after thickening if every original mark in $z+\{-n,\ldots,n\}^d$ is zero. For $\nu$-almost every $b$, the clear sites have **at most one** infinite nearest-neighbor connected component. Existence is not asserted.

## Proof idea

Gayral and Sablik work on an ergodic component, where the number of infinite clusters is almost surely constant. Local changes to the original marks can join clusters, ruling out a finite constant greater than one. If there are infinitely many clusters, a local change can produce a trifurcation in the thickened process. The resulting positive spatial frequency is incompatible with the boundary bound for trifurcations in a box.

## Depends on

- [Translation invariance of a configuration law](../../../../Probability/random-fields/translation-invariance-and-ergodicity-of-random/is-translation-invariant.md)

## Proof depends on

- [Shift-invariant countably valued functions are almost surely constant under ergodicity](../../../../Probability/percolation/phase-transition/number-of-infinite-clusters/ergodic-ae-const-of-shift-invariant.md)

## Sources

- L. Gayral and M. Sablik, [“On the Besicovitch-Stability of Noisy Random Tilings”](https://doi.org/10.1214/23-EJP917), *Electronic Journal of Probability* 28 (2023), paper 25, Definition 3.8 (thickening), Definition 5.4 (finite energy), and Lemma 5.5 and its proof, pp. 23–24.
