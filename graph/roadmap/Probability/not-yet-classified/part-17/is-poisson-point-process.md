# Poisson point process with σ-finite intensity

Let $\nu$ be a σ-finite measure on a
measurable space $S$ and $P$ a probability measure on $\Omega$. A family of measures $N_t(\omega)$
on $S$, for times $t \ge 0$ and outcomes $\omega$, is a Poisson point process of intensity
$\nu$ under $P$ if:

* for every $t$ and every measurable $B$, the count $\omega \mapsto N_t(\omega)(B)$ is
  measurable;
* for every $t$ and $\omega$, $N_t(\omega)$ is a counting measure: a sum
  $\sum_i \delta_{y_i}$ of Dirac masses along a finite or countable family of points
  $y_i \in S$, repetitions allowed;
* for pairwise disjoint measurable sets $B_1, \dots, B_n$, the count processes
  $(N_t(B_1))_{t \ge 0}, \dots, (N_t(B_n))_{t \ge 0}$ are independent, as random elements of
  the space of paths $[0, \infty) \to [0, \infty]$ with the product σ-algebra;
* for every measurable $B$ with $\nu(B) < \infty$, there is a Poisson process $M$ of rate
  $\nu(B)$ with values in $\mathbb N$ (`IsPoissonProcess`) such that
  $N_t(\omega)(B) = M_t(\omega)$ for all $t$ and $\omega$.

The last condition concerns only sets of finite intensity. The definition takes $\nu$
σ-finite and $P$ a probability measure, as the source does (`_hν` and `_hP`); the four
conditions do not use these hypotheses.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, §2.1: the set $M_c^+(S)$ of counting measures, and Definition 2.1 (Poisson point processes).
