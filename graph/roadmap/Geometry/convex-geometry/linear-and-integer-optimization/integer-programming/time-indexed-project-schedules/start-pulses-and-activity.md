# Start pulses, cumulative starts and periods of activity

For one job of positive integer duration $p$, let $0\le e\le\ell$ be integer bounds on its start and $T\ge\ell+p$ an integer. Take binary numbers $x_t$ for $0\le t\le T$ with sum one, zero outside $[e,\ell]$. Put $s=\sum_{t=0}^T t x_t$ and $z_u=\sum_{t=0}^u x_t$ for $0\le u\le T$. Set $x_t=z_t=0$ at negative indices.

Then $s$ is the unique index with $x_s=1$. For each integer $0\le u\le T$, $z_u$ is the indicator of $s\le u$, and

$$
x_u=z_u-z_{u-1},\qquad
z_u-z_{u-p}=\sum_{t=u-p+1}^{u} x_t
=\mathbf{1}_{\{s\le u<s+p\}}.
$$

Here an indicator is one when its condition holds and zero otherwise.

## Depends on

- [Project schedules with integer start windows](project-start-windows.md): use the window and activity convention for one job.

## Proof depends on

None.

## Sources

- C. Artigues, [*On the strength of time-indexed formulations for the resource-constrained project scheduling problem*](https://hal.science/hal-01461447v1/document), Operations Research Letters 45 (2017), 154–159, HAL version 1, §2.1, (4)–(6) and the start-time expression after (6), §2.2, (8) and the transformations following (15), and the opening of §2.3 (the on/off variable).
