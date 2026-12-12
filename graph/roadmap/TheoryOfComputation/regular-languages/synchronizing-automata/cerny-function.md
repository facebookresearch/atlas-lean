# Černý function

For a positive integer $n$, the **Černý function** $C(n)$ is the maximum [reset threshold](reset-threshold.md) over all synchronizing complete deterministic automata with exactly $n$ states. The alphabet ranges over all finite nonempty alphabets; neither its cardinality nor its actions are fixed. This maximum is attained: the definition specifies an automaton attaining it and an upper bound by $C(n)$ for every automaton in the stated class.

The maximum can be taken over automata on one fixed $n$-element state set whose letters are distinct transformations of that set. Replacing all letters with their actions preserves reset lengths in both directions, and there are only finitely many sets of transformations on those states.

## Sources

- M. V. Volkov, [*List of results on the Černý conjecture and reset thresholds for synchronizing automata*](https://arxiv.org/abs/2508.15655v4), arXiv:2508.15655v4, §1.2, for the extremal function.
- ATLAS, [specification `Cslib.FLTS.CernyMaximum` and definition `Cslib.FLTS.cernyFunction`](https://github.com/facebookresearch/atlas-lean/blob/fa16442af9f88405d3cddad18a5dcbd03535a642/CSLibExt/Computability/Automata/DA/ResetThreshold.lean#L155-L191).
