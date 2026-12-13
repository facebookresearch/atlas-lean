# A one-tape halting reduction within an Ω(n log n) time bound

Let $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$ satisfy $T(n) \ge n + 1$ for every $n \in \mathbb{N}$ and $T(n) = \Omega(n \log n)$. There is an algorithm that, from any deterministic one-tape Turing machine $H$, constructs a deterministic one-tape Turing machine $\widetilde H$ such that

$$H(\varepsilon) = \infty \quad\Longleftrightarrow\quad \widetilde H\text{ runs in time }T(n) \quad\Longleftrightarrow\quad \widetilde H\text{ halts on every input}.$$

Here $H(\varepsilon) = \infty$ means that $H$ does not halt on the empty input. The asymptotic hypothesis is the non-strict order condition: there are $k > 0$ and $N \in \mathbb{N}$ such that $T(n) \ge k n \log n$ for every $n \ge N$.

## Proof sketch

Choose integers $C$ and $n_0$ with $6 \le C \le n_0$ and

$$T(n) \ge 3n\log_C n + 6n + 1$$

for every $n \ge n_0$. On an input of length $n < n_0$, the constructed machine accepts in $n+1$ steps. For $n \ge n_0$, it replaces the input by a block between two permanent end markers. Each subsequent pass traverses this whole block. Repeated passes thin the block by a factor of $C$, leaving enough passes to simulate successively more steps of $H$ on the empty input, while at most $\lceil\log_C n\rceil$ simulation passes fit within $T(n)$.

If the counter block is exhausted before the simulated computation halts, $\widetilde H$ halts within the bound. If the simulation of $H$ halts first, $\widetilde H$ enters an infinite loop. Since the number of simulated steps tends to infinity with $n$, $\widetilde H$ runs within $T(n)$ on every input exactly when $H$ never halts on the empty input.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed pages of the fixed version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Lemma 4.1 and its construction (pp. 7–8).
