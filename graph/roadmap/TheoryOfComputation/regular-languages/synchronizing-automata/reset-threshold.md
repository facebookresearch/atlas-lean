# Reset threshold

Let $A$ be a deterministic transition system: it has a state set $Q$, an alphabet $\Sigma$, and a total transition function $Q\times\Sigma\to Q$. A word is a finite list of letters. Assume at least one word is synchronizing in the pairwise sense: it sends every pair of states to equal states. The **reset threshold** is the least natural number $k$ such that a synchronizing word of length $k$ exists. In particular, the empty word has length zero. The definition is only made when some synchronizing word exists.

The pairwise definition includes the empty state set, where all words satisfy it vacuously. On a nonempty state set it agrees with [sending every state to a common target](is-sync-trace-iff-exists-forall-mtr-eq.md); in that setting this is the usual reset threshold of a synchronizing automaton.

## Sources

- ATLAS, [definition `Cslib.FLTS.resetThreshold`](https://github.com/facebookresearch/atlas-lean/blob/fa16442af9f88405d3cddad18a5dcbd03535a642/CSLibExt/Computability/Automata/DA/ResetThreshold.lean#L41-L69).
- M. V. Volkov, [*List of results on the Černý conjecture and reset thresholds for synchronizing automata*](https://arxiv.org/abs/2508.15655v4), arXiv:2508.15655v4, §1.2, for complete finite automata with nonempty state set and alphabet.
