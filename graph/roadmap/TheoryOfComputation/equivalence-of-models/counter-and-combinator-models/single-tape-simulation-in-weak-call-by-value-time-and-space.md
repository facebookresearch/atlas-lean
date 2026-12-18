# Single-tape simulation in weak call-by-value time and space

Let $M$ be a deterministic single-tape Turing machine in the model of Dal Lago and Accattoli. Suppose $M$ computes a function $f:A^*\to A^*$ on words over a finite alphabet $A$, in time $T$ and space $S$. There is a closed weak call-by-value λ-term $\overline M$ such that, for every $x\in A^*$,

$$
\overline M\,\ulcorner x\urcorner_A\;\succ^*\;\ulcorner f(x)\urcorner_A.
$$

Writing $n=|x|$, the **same term** satisfies both bounds:

$$
\bigl\|\overline M\,\ulcorner x\urcorner_A\bigr\|_T\in O(n+T(n)),\qquad
\bigl\|\overline M\,\ulcorner x\urcorner_A\bigr\|_S\in O(n+S(n)).
$$

The simulator belongs to the deterministic λ-fragment. Here the words are Scott-encoded, $\succ^*$ denotes zero or more weak call-by-value steps, time counts β-steps, and space measures the largest term in the reduction.

## Depends on

- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)
- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md)
- [Scott encoding of symbols and words](scott-encoding-of-symbols-and-words.md)
- [The weak call-by-value λ-calculus and its time and space measures](weak-call-by-value-lambda-calculus-and-its-cost-measures.md)

## Proof depends on

- [Weak strategies on the deterministic λ-fragment](weak-strategies-on-the-deterministic-lambda-fragment.md)
- [Building the Scott-encoded initial configuration](building-the-scott-encoded-initial-configuration.md)
- [Executing the encoded machine to its final configuration](executing-the-encoded-machine-to-its-final-configuration.md)
- [Extracting a Scott word from a final configuration](extracting-a-scott-word-from-a-final-configuration.md)
- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md) — the final-configuration size bound used to charge extraction to $O(n+T(n))$.
- [Space accounting for intermediate simulation terms](space-accounting-for-intermediate-simulation-terms.md)

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, [“The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space”](https://doi.org/10.1145/3371095), POPL 2020, §5, p. 27:14, Theorem 5.1, parts (1)–(3).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, Theorem 5.5 (the simulator used by Theorem 5.1).
- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, Theorem 6.1 (the earlier time bound for head reduction).
- Ugo Dal Lago and Simone Martini, [“On Constructor Rewrite Systems and the Lambda Calculus”](https://doi.org/10.2168/LMCS-8(3:12)2012), LMCS 8(3:12), Theorem 4.17 (a weak call-by-value time bound for its own encoding, not the space bound above).
