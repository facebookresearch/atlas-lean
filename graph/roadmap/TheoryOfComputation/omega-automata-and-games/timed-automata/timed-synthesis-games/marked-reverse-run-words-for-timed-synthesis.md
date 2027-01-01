# Marked reverse run words for timed synthesis

Let $M$ be a lossy counter machine with four counters $C=\{c_1,c_2,c_3,c_4\}$, finite location set $Q$, initial location $q_{\mathrm{ini}}$ and instruction set $\Delta$. An instruction records its source, operation and target. Losses are allowed before and after the operation: for a zero test on $c$, the output valuation is at most the input valuation coordinatewise and must be zero on $c$.

For a valuation $\mu:C\to\mathbb N$ put

$$
E(\mu)=c_1^{\mu(c_1)}c_2^{\mu(c_2)}c_3^{\mu(c_3)}c_4^{\mu(c_4)}.
$$

Number the configurations of a finite run in reverse order, so $(p_n,\mu_n)=(q_{\mathrm{ini}},0)$, $n\ge 1$, and $\delta_i\in\Delta$ takes $(p_{i+1},\mu_{i+1})$ to $(p_i,\mu_i)$ for $1\le i<n$. Its word over the counter names, instructions and two distinct boundary markers is

$$
\triangleright\ E(\mu_1)\ \delta_1\ E(\mu_2)\ \cdots\ \delta_{n-1}\ E(\mu_n)\ \triangleleft.
$$

There are no separate location letters. Empty valuation blocks contribute no symbols. For a run with no instructions the word consists of the two markers alone. This is the untimed word, before the assignment of timestamps.

## Depends on

- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)

## Proof depends on

None.

## Sources

- R. Piórkowski, [*Tame the Infinite: Simplification Problems for Infinite-State Systems*](https://www.mimuw.edu.pl/media/uploads/doctorates/thesis-radoslaw-piorkowski.pdf), PhD thesis, University of Warsaw (2022), §8.1, p. 120, including footnote 1, and §8.2, pp. 120–122, especially (8.1)–(8.2) on p. 121.
