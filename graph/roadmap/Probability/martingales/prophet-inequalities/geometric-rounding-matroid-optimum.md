# Geometric rounding of weights and the matroid optimum

Rounding each nonnegative weight down to an integer power of a base $B > 1$ lowers the largest total weight of an independent set of a matroid by at most a factor $B$.

Let $n \ge 0$, let $M$ be a [matroid](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md) on the labels $[n] = \{0, \dots, n-1\}$, and let $B > 1$ be real. For real $x$ put

$$
\lfloor x \rfloor_B = \begin{cases} B^{\lfloor \log_B x \rfloor} & \text{if } x > 0, \\ 0 & \text{if } x \le 0, \end{cases}
$$

where $\lfloor y \rfloor$ is the largest integer at most $y$, and round a weight vector coordinatewise: $(\lfloor w \rfloor_B)_e = \lfloor w_e \rfloor_B$. Then for every $w \in [0, \infty)^n$,

$$
\mathrm{OPT}_M(w) \le B \cdot \mathrm{OPT}_M(\lfloor w \rfloor_B),
$$

where $\mathrm{OPT}_M$ is the [offline optimum](offline-optimum.md), the largest total weight of an independent set of $M$, the empty set included.

## Depends on

- [Matroids](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Offline Optimum](offline-optimum.md)

## Proof depends on

None.

## Sources

- [Pinned `OAI.MatroidProphet.optimum_rounding_bound`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Rounding.lean#L103-L114), with [the rounding `roundedLevel` and `roundedWeight`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Rounding.lean#L16-L23); [its use in the proof of `complete_hidden_guarantee`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Main.lean#L42). [Kernel-check receipt, `MatroidSecretary`](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §3.1, the rounding and inequality (3.2), p. 6. The manuscript is a preprint.
