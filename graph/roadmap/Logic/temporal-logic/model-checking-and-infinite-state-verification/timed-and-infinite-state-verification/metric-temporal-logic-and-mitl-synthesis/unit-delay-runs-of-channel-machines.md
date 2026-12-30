# Halting computations of channel machines as runs with unit delays

Let $\mathcal{S} = \langle S, s_0, s_{\mathrm{halt}}, M, \Delta \rangle$ be a [deterministic channel machine](deterministic-channel-machines.md). A
**unit-delay run** of $\mathcal{S}$ is a sequence $(a_1, \tau_1), \dots, (a_n, \tau_n)$, $n \ge 1$, with $a_i \in \{m!, m? : m \in M\}$ and real numbers
$0 \le \tau_1 < \dots < \tau_n$, such that:

1. $a_1 \cdots a_n$ labels a path from $s_0$ to $s_{\mathrm{halt}}$ in the finite graph $(S, \Delta)$, where the content of the channel is
   ignored;
2. for every $j$ with $a_j = m?$ there is an $i$ with $a_i = m!$ and $\tau_i = \tau_j - 1$;
3. for every $i$ with $a_i = m!$ and $\tau_n \ge \tau_i + 1$ there is a $j$ with $a_j = m?$ and $\tau_j = \tau_i + 1$.

Then $\mathcal{S}$ has a halting computation if and only if it has a unit-delay run.

## Depends on

- [Deterministic channel machines](deterministic-channel-machines.md)

## Proof depends on

- [Extending a unit-delay timing without changing earlier times](extending-unit-delay-prefixes.md)

## Expansion

Check the delay convention against the source. For the converse, identify
the reads in a unit-delay run with an initial segment of the writes in
order, allowing messages whose deadlines are later than the last event.

## Sources

- The result is derived here. The encoding of a channel by delays of one time unit is used in H.-M. Ho, R. Zhou and T. M. Jones, "On
  Verifying Timed Hyperproperties", TIME 2019, LIPIcs 147, article 20,
  doi:[10.4230/LIPIcs.TIME.2019.20](https://doi.org/10.4230/LIPIcs.TIME.2019.20), the proof of Theorem 13, pp. 20:11–12 (not read;
  unverified).
