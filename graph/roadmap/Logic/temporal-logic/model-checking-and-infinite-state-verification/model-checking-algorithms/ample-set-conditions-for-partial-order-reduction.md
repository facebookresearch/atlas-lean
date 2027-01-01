# Ample-set conditions for partial-order reduction

Let $TS$ be a finite transition system without terminal states whose transitions are labelled by actions, each action enabled in a state $s$ leading to a unique successor. Two actions $\alpha \ne \beta$ are *independent* if whenever both are enabled in $s$, executing either keeps the other enabled and executing them in either order leads to the same state. A function assigning to each state $s$ a set $\mathrm{ample}(s) \subseteq \mathrm{Act}(s)$ of enabled actions satisfies the ample-set conditions if

- (A1) $\mathrm{ample}(s) \ne \emptyset$;
- (A2) for every finite execution $s \xrightarrow{\beta_1} s_1 \cdots \xrightarrow{\beta_n} s_n \xrightarrow{\alpha} t$ of $TS$ in which $\alpha \notin \mathrm{ample}(s)$ depends on some action of $\mathrm{ample}(s)$, some $\beta_i$ belongs to $\mathrm{ample}(s)$;
- (A3) if $\mathrm{ample}(s) \ne \mathrm{Act}(s)$ then every action of $\mathrm{ample}(s)$ is a stutter action (it does not change the atomic propositions);
- (A4) for every cycle $s_0 s_1 \cdots s_n = s_0$ of the reduced system and every action $\alpha$ enabled in some state $s_i$ of the cycle, $\alpha \in \mathrm{ample}(s_j)$ for some state $s_j$ of the cycle.

Conditions (A1)–(A3) are imposed on the states of the reduced system and (A4) on its cycles. The stronger requirement that every cycle of the reduced system contain a state $s$ with $\mathrm{ample}(s) = \mathrm{Act}(s)$ implies (A4) in the presence of (A2) and is a common sufficient variant.

The reduced system explores from each state only the transitions of its ample set.

Here $\mathrm{Act}(s)$ is the set of actions enabled at $s$ in $TS$. The state and action sets are finite. Each state is labelled by the set of atomic propositions true there. A stutter action preserves this set wherever it fires.

The selection must consist of enabled actions at every state, even outside the reduction. The starting states in (A1)–(A3) and the cycles in (A4) must be reachable from a specified set of initial states by zero or more reduced steps. In (A2) the execution is in the original system, the prefix may be empty ($n = 0$), the selection is fixed at the starting state $s$, and dependence means failure of independence. A cycle is a closed walk of positive length; vertices may repeat.

## Depends on

- [Ample System](partial-order-reduction-and-stutter-equivalence/ample-system.md)
- [Independent](partial-order-reduction-and-stutter-equivalence/independent.md)
- [Is Stutter Action](partial-order-reduction-and-stutter-equivalence/is-stutter-action.md)
- [Reduced](partial-order-reduction-and-stutter-equivalence/reduced.md)
- [Reduced Reachable](partial-order-reduction-and-stutter-equivalence/reduced-reachable.md)
- [Cond A1](partial-order-reduction-and-stutter-equivalence/cond-a1.md)
- [Cond A2](partial-order-reduction-and-stutter-equivalence/cond-a2.md)
- [Cond A3](partial-order-reduction-and-stutter-equivalence/cond-a3.md)
- [Cond A4](partial-order-reduction-and-stutter-equivalence/cond-a4.md)
- [Ample Conditions](partial-order-reduction-and-stutter-equivalence/ample-conditions.md)

## Proof depends on

- [Independent iff](partial-order-reduction-and-stutter-equivalence/independent-iff.md)
- [Independent has Out Label](partial-order-reduction-and-stutter-equivalence/independent-has-out-label.md)
- [Reduced tr](partial-order-reduction-and-stutter-equivalence/reduced-tr.md)
- [Reduced Reachable step](partial-order-reduction-and-stutter-equivalence/reduced-reachable-step.md)

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008
- J.-P. Katoen, *Model Checking*, Lecture 17: Partial-order reduction, RWTH Aachen University, 2019, slides 31–36, <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec17.pdf>
