# Uniform total-variation estimate after Thorp sweeps

There is a real $P\ge 2$ such that, for every integer $d\ge 1$, every integer $v$ with $2v\ge P$, and every deterministic initial deck of size $N=2^d$, the distribution of the full permutation after $v$ independent forward Thorp sweeps is within total-variation distance $\tfrac12 N^{-5}$ of uniform. Each sweep consists of $d$ physical steps, and total variation is half the sum of the absolute differences of the probabilities.

Morris (2013) showed that the mixing time is $O(\log^3 n)$ when $n$ is a power of two (abstract). The fixed-sweep estimate above is the total-variation clause of the named checked Lean statement `MainStatement`; its other clause concerns the [regular Fourier trace](regular-fourier-trace-bound-for-thorp-sweeps.md).

## Depends on

- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md), for the probability law and total-variation convention.

## Proof depends on

- [Thorp sweep total variation is bounded by the nontrivial Fourier tail](thorp-sweep-variation-fourier-tail.md), which bounds the squared doubled distance by $T_d(v)$ for any deterministic start.
- The uniform tail estimate `uniform_tail_bound` supplies one integer $u\ge 1$ with $T_d(v)\le N^{-10}$ for every $d\ge 1$ and every natural $v\ge u$. Its proof bounds the nontrivial block terms at fixed first-row deficiency and sums those bounds over the shapes. It is a separate input, not an inference from the sibling trace conclusion.

Choose $P=2u$. Then $2v\ge P$ implies $v\ge u\ge 1$, so interpreting the integer $v$ as a natural number does not change it. The doubled distance is nonnegative; taking the square root of its bound $N^{-10}$ and dividing by two gives $\tfrac12 N^{-5}$. The same $P$ works in all dimensions and for all such sweep counts and starts.

## Sources

- [Checked `MainStatement` at the pinned revision](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CoordinateTrace.lean#L356-L364), [solution `distance_of_tail_bound` and `regular_trace_smoothing`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/RegularTrace.lean#L55-L87), and [`uniform_tail_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/TraceDecay.lean#L129-L174). The [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CoordinateTrace.json) names the solution; the [public check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) lists `CoordinateTrace`.
- B. Morris, *Improved mixing time bounds for the Thorp shuffle*, *Combinatorics, Probability and Computing* 22 (2013), 118–132, [doi:10.1017/S0963548312000478](https://doi.org/10.1017/S0963548312000478), abstract; [arXiv:0912.2759](https://arxiv.org/abs/0912.2759).
- OpenAI, [*Random-subspace tests and trace smoothing for coordinate sweeps*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Random-subspace-tests-and-trace-smoothing-for-coordinate-sweeps-September-26-2026/paper.pdf), September 26, 2026, Theorem 1.1, p. 2 (unrefereed preprint).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
