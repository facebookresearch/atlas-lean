# Reachability from zero in a lossy counter machine

Let $M$ be a lossy counter machine with a finite set of locations, counters $z_1,\ldots,z_n$ taking values in $\mathbb N$, and a designated location $\ell_0$. A configuration consists of a location and a vector of counter values. The reachability set of $\langle\ell_0,(0,\ldots,0)\rangle$ consists of all configurations reachable from it by finite runs of $M$.

In the step convention of Almagor and Yeshurun, write $a_j$ and $b_j$ for counter $j$ before and after an instruction on counter $k$. In all three cases $b_j\le a_j$ for $j\ne k$. The inequalities are in the integers: on an increment, $b_k\le a_k+1$; on a decrement, $b_k\le a_k-1$; on a zero test, $b_k=a_k=0$.

## Depends on

- [Lossy counter machines (instructions and configurations)](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)

## Proof depends on

None.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4, p. 18:5 (lossy steps, runs, reachability sets, and the initial configuration in Lemma 3).
