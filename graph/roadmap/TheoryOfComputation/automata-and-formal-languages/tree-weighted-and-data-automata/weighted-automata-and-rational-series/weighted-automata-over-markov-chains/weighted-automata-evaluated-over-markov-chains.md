# Weighted automata evaluated over Markov chains

Evaluation gives a pair: the expected value of a word drawn from the chain and the cumulative distribution function of that value. The automaton minimizes over runs **after** the whole word is fixed, not as the chain generates letters.

**Weighted automaton.** Let $\Sigma$ be a finite alphabet and $Q$ a finite state set. A nondeterministic automaton $\mathcal A$ has initial and final sets $Q_0,F\subseteq Q$ and a relation $\delta\subseteq Q\times\Sigma\times Q$. Each enabled transition has a rational weight. A run starts in $Q_0$ and follows transitions labelled by the successive letters. Write $c_i$ for the weight at step $i$, starting at $i=0$.

- On a finite word of length $n$, take the infimum of $\sum_{i=0}^{n-1}c_i$ over runs ending in $F$ (Sum). The empty word has an accepting run of sum zero precisely when $Q_0\cap F\ne\varnothing$.
- On an infinite word, take the infimum over all infinite runs of $\limsup_{n\to\infty} n^{-1}\sum_{i=0}^{n-1} c_i$, using only $n\ge 1$ (LimAvg). There is no final-state condition.

In both cases the resulting word value $v(w)$ is $+\infty$ if the set of eligible runs is empty.

**Word law.** The finite alphabet, the finite source state set $S$ and the set of finite words carry discrete measurable structures. There are two cases:

- For Sum, each live state has a probability row on $(\Sigma\times S)\cup\{\mathrm{stop}\}$. A pair emits its letter and moves to its next state. Stopping emits nothing and merges all terminal destinations into one outcome. From every live state a finite path of positive probability, possibly empty, must reach a state with positive stop probability. Starting in the specified live state, the mass of a complete word sums the products of path probabilities **including** the final stop. An initially terminal source gives the empty word mass one.
- For LimAvg, each state has a probability row on $\Sigma\times S$. The initial state makes the first draw. The mass of a [prefix cylinder](../part-02/word-law-cylinder.md) sums path products over all destinations, with no stop factor. Use the completion of this law on infinite words.

**Evaluation.** For the corresponding word law $\mu$, the two outputs are

$$
\left(\int v^+\,d\mu-\int v^-\,d\mu,\quad x\mapsto\mu\{w:v(w)\le x\}\right),\qquad x\in\mathbb R.
$$

Here $v^+=\max(v,0)$ and $v^-=\max(-v,0)$. The integrals are lower Lebesgue integrals. The extended-real subtraction convention assigns $-\infty$ to $+\infty-(+\infty)$; this case is not a defined expectation. Rows may have real probabilities. The computational questions ask for the first output or the second at a rational threshold, restricting input chains to rational rows.

## Remarks

The source's claims beyond the statement above.

Michaliszyn and Otop, §2 (not read; unverified): see [normalization for terminating chains](../part-03/stopping-probability.md), [measurability for streams](../part-03/null-measurable-lim-avg-value.md), the criteria for infinite expectation for [Sum](../part-03/sum-expectation-eq-top-iff.md) and [LimAvg](../part-03/lim-avg-expectation-eq-top-iff.md), and the corresponding [Sum](../part-03/sum-expectation-mem-icc.md) and [LimAvg](../part-03/lim-avg-expectation-mem-icc.md) bounds.

Michaliszyn and Otop, §3, Theorem 6 (not read; unverified): see the examples of transcendental values for [finite words](../part-03/exists-transcendental-sum.md) and [infinite words](../part-03/exists-transcendental-lim-avg.md).

## Sources

- J. Michaliszyn and J. Otop, *Non-deterministic weighted automata evaluated over Markov chains*, Journal of Computer and System Sciences 108 (2020), 118–136, doi:10.1016/j.jcss.2019.10.001 (not read; unverified). Section and theorem numbers refer to arXiv:1908.04625v2, §2 and §3, Theorem 6 (not read; unverified).
