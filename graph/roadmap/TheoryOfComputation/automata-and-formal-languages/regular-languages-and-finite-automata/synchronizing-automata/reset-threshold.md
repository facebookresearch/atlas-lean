# Reset threshold

Fix a total deterministic transition system on a state set $Q$ over an alphabet $\Sigma$.
A [reset word](synchronizing-automata-and-reset-words.md) is a finite word whose runs from
any two states end at the same state. Assume that at least one reset word exists. The **reset
threshold** of the system is the least length of a reset word, including length zero if the
empty word resets it. Equivalently, it is the minimum of the nonempty set of reset lengths.
It is defined only with a witness of synchronizability; no finite-carrier or nonempty-carrier
hypothesis is required.

## Related topics

- [Attainment and minimality of the threshold](is-least-reset-threshold.md)
- [The Černý function](cerny-function.md)

## Sources

- M. V. Volkov, *List of results on the Černý conjecture and reset thresholds for synchronizing
  automata*, [arXiv:2508.15655v4](https://arxiv.org/abs/2508.15655v4), §1.2, definition of the
  reset threshold for synchronizing DFA.
