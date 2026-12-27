# Synchronizing automata and reset words

Let $Q$ be a state set, $\Sigma$ an alphabet, and $\delta \colon Q\times\Sigma\to Q$ a total
deterministic transition function. For a finite word $w$ over $\Sigma$, write $q\cdot w$ for
the state reached from $q$ by applying the transitions in order; the empty word leaves $q$
unchanged. No initial or final state is part of the model.

A word $w$ is a *reset word* if $q\cdot w=q'\cdot w$ for every pair of states $q,q'\in Q$.
An automaton is *synchronizing* if there is such a word. The **set of reset lengths** consists
of the natural numbers $k$ for which there is a reset word $w$ with $|w|=k$.

This set is defined without finiteness or nonemptiness assumptions on $Q$ or $\Sigma$.
For nonempty $Q$, the [common-target criterion](is-sync-trace-iff-exists-forall-mtr-eq.md)
relates the pairwise definition to sending every state to a single state of $Q$. For empty
$Q$, the pairwise condition is vacuous, so all words count, even though no target exists.
The empty word is allowed even when $\Sigma$ is empty.

## Related topics

- [Reset threshold](reset-threshold.md)
- [The Černý function](cerny-function.md)

## Sources

- M. V. Volkov, *List of results on the Černý conjecture and reset thresholds for synchronizing
  automata*, [arXiv:2508.15655v4](https://arxiv.org/abs/2508.15655v4), §§1.1–1.2, for word action
  and reset words in the finite nonempty setting.
