# Project schedules with integer start windows

Let $J$ be a finite nonempty set of jobs, $E$ a set of precedence pairs of jobs and $R$ a finite set of renewable resources. Job $j$ has positive integer duration $p_j$ and integer start window $[e_j,\ell_j]$ with $0\le e_j\le\ell_j$. Resource $r$ has constant integer capacity $C_r\ge 0$. The demand $a_{jr}$ of job $j$ for resource $r$ is a nonnegative integer.

A feasible nonpreemptive schedule assigns each $j$ an integer start $s_j$ in its window. It requires $s_i+p_i\le s_j$ for each $(i,j)\in E$. At every integer period $u\ge 0$ and for each $r\in R$ it requires

$$
\sum_{j\in J:\ s_j\le u<s_j+p_j}a_{jr}\le C_r.
$$

Thus the period in which a job starts counts towards its load, but the period beginning at its completion does not.

## Depends on

None.

## Proof depends on

None.

## Related results

- [Feasible RCPSP instances](../../../../../TheoryOfComputation/np-completeness/scheduling/resource-constrained-project-scheduling/rcpspfeasible.md): the one-resource decision problem uses a common deadline.

## Sources

- C. Artigues, [*On the strength of time-indexed formulations for the resource-constrained project scheduling problem*](https://hal.science/hal-01461447v1/document), Operations Research Letters 45 (2017), 154–159, HAL version 1, §1 (positive durations, integer windows and demands) and §2.1, constraints (2)–(6).
- S. Demassey, C. Artigues and P. Michelon, [*Constraint-Propagation-Based Cutting Planes: An Application to the Resource-Constrained Project Scheduling Problem*](https://hal.science/hal-01980644v1/document), INFORMS Journal on Computing 17 (2005), 52–65, HAL version 1, §2, pp. 2–3 of the manuscript (precedence and the half-open activity convention).
