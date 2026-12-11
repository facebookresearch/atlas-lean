# The label set of a fixed-length uniform prefix

Let $\sigma$ be a [uniform permutation](../uniform-arrival-law.md) of the $n$ labels of $E=\{0,\ldots,n-1\}$, and fix an integer $0\le k\le n$. For a subset $S\subseteq E$, the set $P$ of the first $k$ labels of $\sigma$ has the atom probabilities

$$
\Pr(P=S)=
\begin{cases}
\displaystyle\frac{1}{\binom{n}{k}}, & |S|=k,\\
0, & |S|\ne k.
\end{cases}
$$

This is the law of the unordered label set. For $k=0$ it gives the empty set, and for $k=n$ it gives the full set; these coincide at $n=0$.

## Depends on

- [Arrival order](../arrival-order.md)
- [Uniform arrival law](../uniform-arrival-law.md)

## Proof depends on

None.

## Sources

- OpenAI, [`OAI.MatroidProphet.Secretary.uniform_prefix_average`, `uniform_prefix_atom`, and `integral_uniform_prefix`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Secretary/Prefix.lean#L98-L136), at commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`; [MatroidSecretary kernel receipt](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json), 10 October 2026.
