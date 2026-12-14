# Ample-set conditions for partial-order reduction

Let $TS$ be an [ample system](partial-order-reduction-and-stutter-equivalence/ample-system.md): it has finite sets of states and actions, a set of initial states and an atomic-proposition labelling of states. Each enabled action leads to a unique successor, and each state has at least one enabled action. A selection $\mathrm{ample}$ assigns a set of actions to each state. The [reduced transition system](partial-order-reduction-and-stutter-equivalence/reduced.md) keeps all states and retains a transition from $s$ exactly when its label belongs to $\mathrm{ample}(s)$.

The selection satisfies the *ample-set conditions* when it satisfies all four of the following. In each clause the starting state $s$ is [reachable from the initial set in the reduced system](partial-order-reduction-and-stutter-equivalence/reduced-reachable.md). Let $\mathrm{Act}(s)$ be the actions enabled at $s$ in the original system.

- [(A1)](partial-order-reduction-and-stutter-equivalence/cond-a1.md) $\mathrm{ample}(s)$ is a nonempty subset of $\mathrm{Act}(s)$.
- [(A2)](partial-order-reduction-and-stutter-equivalence/cond-a2.md) Every finite run in the original system from $s$ that avoids $\mathrm{ample}(s)$ uses only actions [independent](partial-order-reduction-and-stutter-equivalence/independent.md) of every action in $\mathrm{ample}(s)$. The set being avoided is fixed at the starting state, not recomputed along the run. This is the avoiding-prefix reading of the source condition.
- [(A3)](partial-order-reduction-and-stutter-equivalence/cond-a3.md) If $\mathrm{ample}(s)\ne\mathrm{Act}(s)$, each selected action is a [stutter action](partial-order-reduction-and-stutter-equivalence/is-stutter-action.md): every transition with that action in the original system preserves the atomic-proposition label.
- [(A4)](partial-order-reduction-and-stutter-equivalence/cond-a4.md) On each positive-length closed walk from $s$ in the reduced system, every action enabled in the original system at some visited state is selected at some visited state. A visited state is reached by a prefix of the walk, possibly empty.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008
- J.-P. Katoen, *Model Checking*, Lecture 17: Partial-order reduction, RWTH Aachen University, 2019, slides 31–36, <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec17.pdf>
