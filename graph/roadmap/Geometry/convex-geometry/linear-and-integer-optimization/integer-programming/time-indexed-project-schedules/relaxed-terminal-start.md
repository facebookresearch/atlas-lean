# A lower bound from the relaxed terminal start

Take a nonempty finite project with positive integer job durations $p_j$, nonnegative integer demands $a_{jr}$, positive integer renewable capacities $C_r$ and a precedence order. Starts are nonnegative integers, processing is nonpreemptive and the objective is to minimize the latest job completion. Suppose an integer $T$ is an **upper bound** on the optimal makespan.

Add a source $b$ preceding every real job and a terminal job $f$ following every real job. Both have duration and demands zero. Write $V$ for the augmented job set and $E$ for the augmented precedence pairs. For $D=\{0,\ldots,T\}$, minimize $s_f$ over real variables $0\le y_{jt}\le 1$ for $j\in V$ and $t\in D$, with

$$
\sum_{t\in D}y_{jt}=1,\qquad s_j=\sum_{t\in D}t y_{jt}\quad(j\in V),
$$

$$
s_j-s_i\ge p_i\quad((i,j)\in E),\qquad
\sum_{j\in V}a_{jr}\sum_{t\in D:\ u-p_j<t\le u}y_{jt}\le C_r
$$

for every resource $r$ and $u\in D$ in the capacity inequalities. An empty sum is zero. The minimum of this linear program is a lower bound on the optimal project makespan.

## Depends on

- [Project schedules with integer start windows](project-start-windows.md): use the real jobs’ precedence and per-period load conventions, with no individual release dates or deadlines.
- [Mixed-integer linear programs](../mixed-integer-linear-models/mixed-integer-linear-program.md): relax the binary starts to real entries between zero and one.

## Proof depends on

- [Binary start variables for project schedules](binary-start-formulation.md): represent real jobs finishing by the horizon by starts in the windows from zero to the horizon minus their durations.
- [The LP relaxation bounds a mixed-integer maximum](../mixed-integer-linear-models/lp-relaxation-upper-bound.md): use the negative of the terminal start as a maximization objective.

## Sources

- S. Demassey, C. Artigues and P. Michelon, [*Constraint-Propagation-Based Cutting Planes: An Application to the Resource-Constrained Project Scheduling Problem*](https://hal.science/hal-01980644v1/document), INFORMS Journal on Computing 17 (2005), 52–65, HAL version 1, §2 (including the assumption on the horizon), opening of §3 (LP lower bound) and §3.2, objective and (D1)–(D4), pp. 2–4 of the manuscript.
