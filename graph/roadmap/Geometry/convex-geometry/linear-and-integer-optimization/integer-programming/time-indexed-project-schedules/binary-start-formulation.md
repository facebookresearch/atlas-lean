# Binary start variables for project schedules

Consider a project with integer start windows $[e_j,\ell_j]$, positive durations $p_j$, precedence pairs $E$, demands $a_{jr}$ and capacities $C_r$ as in the schedule definition. Write $J$ for its jobs and $R$ for its resources. Set $T=\max_{j\in J}(\ell_j+p_j)$ and $D=\{0,\ldots,T\}$.

Feasible schedules correspond bijectively to binary arrays $(x_{jt})_{j\in J,t\in D}$ satisfying the following constraints. Each row sums to one and is zero outside its start window. With $s_j=\sum_{t\in D}t x_{jt}$, require

$$
s_i+p_i\le s_j\quad ((i,j)\in E),
$$

$$
\sum_{j\in J}a_{jr}\sum_{t\in D:\ u-p_j<t\le u}x_{jt}\le C_r
\quad(r\in R,\ u\in D).
$$

The correspondence sends a feasible schedule to the array with $x_{jt}=1$ exactly at $t=s_j$. The inverse is the displayed weighted start rule.

## Depends on

- [Project schedules with integer start windows](project-start-windows.md): use the feasible schedules with nonempty start windows.
- [Mixed-integer linear programs](../mixed-integer-linear-models/mixed-integer-linear-program.md): all start variables are integral, with bounds zero and one.

## Proof depends on

- [Start pulses, cumulative starts and periods of activity](start-pulses-and-activity.md): recover each start and identify each inner sum with the indicator of activity.

## Sources

- C. Artigues, [*On the strength of time-indexed formulations for the resource-constrained project scheduling problem*](https://hal.science/hal-01461447v1/document), Operations Research Letters 45 (2017), 154–159, HAL version 1, §§1 and 2.1, (3)–(6) and the discussion of the aggregated precedence constraints after (7); §2.3, opening activity formula.
- S. Demassey, C. Artigues and P. Michelon, [*Constraint-Propagation-Based Cutting Planes: An Application to the Resource-Constrained Project Scheduling Problem*](https://hal.science/hal-01980644v1/document), INFORMS Journal on Computing 17 (2005), 52–65, HAL version 1, §2 and §3.2, (D1)–(D4), especially the indexing of (D2) by precedence pairs.
