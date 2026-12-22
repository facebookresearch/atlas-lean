# Information bounds for detection delay

Suppose independent observations have density $f_0$ before an unknown change and $f_1$ afterwards, with finite positive information $K = \int f_1 \log(f_1/f_0)$. For $\gamma > 1$, Page's CUSUM alarm at level $\log\gamma$ is the first signal from one-sided likelihood-ratio tests started at every observation. Its mean time to false alarm is at least $\gamma$. Its worst conditional mean delay, counting the first changed observation, equals its mean stopping time when the change occurs at observation 1. As $\gamma$ grows, this delay and the infimum of worst conditional mean delays over all observation stopping times with mean time to false alarm at least $\gamma$ are both asymptotic to $\log\gamma/K$.

## Idea

A long mean time to false alarm need not protect every short window. It does guarantee a window with little chance of an alarm given survival to its start. Put the change there. For an alarm inside the window, compare the log-likelihood ratio at the alarm with a cutoff. Below the cutoff, a change of measure bounds the alarm probability in terms of the false-alarm probability. At or above the cutoff, the running maximum must be unusually large. For CUSUM, one test starts exactly at the change and accumulates information at mean rate $K$.

## Statements

- [CUSUM as parallel tests and its minimax delay](cusum-by-parallel-tests.md)
- [A low false-alarm probability on a disjoint window](aligned-false-alarm-window.md)
- [Change of measure for an alarm in a short window](stopped-likelihood-window.md)
- [Maximum post-change log-likelihood ratio for independent observations](post-change-maximum.md)
- [Lorden's bound for parallel stopping rules](parallel-stopping-rules.md)
- [Error and mean passage time of a one-sided likelihood-ratio test](one-sided-sprt.md)
