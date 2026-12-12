# Recursion and stopping in the transition simulator

The transition simulator retains a continuation while it dispatches on the encoded state and scanned symbol. Its two outcomes have different destinations: another invocation of the simulator, or the continuation with the encoded final configuration.

## Expansion

Identify the recursive term for the transition table and its unfolding in the deterministic fragment. For the same $\mathsf{trans}_M$ that simulates a transition, record the stopping bound: for fixed $M$, every configuration $C$ in the final state and every continuation value $k$,

$$
\mathsf{trans}_M\,k\,\ulcorner C\urcorner_M
\;\to_{\mathrm{det}}^{O(1)}\; k\,\ulcorner C\urcorner_M.
$$

The number of β-steps to that application is bounded independently of the length of the final tape, including when the machine starts in the final state. It does not include evaluating $k$ or extracting the output.

## Depends on

- [Scott encoding of a tape configuration](scott-encoding-of-a-tape-configuration.md)
- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

- [Bounded unfolding of the call-by-value fixpoint](bounded-unfolding-of-the-call-by-value-fixpoint.md)

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (the transition term, its case analysis and its continuation).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §2 (call-by-value fixpoint) and §5, Lemma 5.3, p. 11 (transition table and constant-cost final branch).
