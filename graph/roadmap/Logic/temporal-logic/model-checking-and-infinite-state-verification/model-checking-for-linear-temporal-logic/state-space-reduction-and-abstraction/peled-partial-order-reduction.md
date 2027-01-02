# Peled: partial-order reduction preserves next-free LTL

For action-deterministic state-labelled transition systems without terminal states, a reduced graph built from ample sets satisfying the non-emptiness, dependency, invisibility and cycle conditions is stuttering equivalent to the full graph, so both satisfy the same next-free linear temporal formulas.

**Theorem (Peled, 1993).** Let $TS = (S, \mathit{Act}, \to, s_0, L)$ be a finite transition system that is action-deterministic (for each state $s$ and action $\alpha$ enabled at $s$ there is exactly one $\alpha$-successor $\alpha(s)$), has no terminal states (every state enables some action), and whose states are labelled by sets $L(s)$ of atomic propositions. Two infinite words over $2^{AP}$ are *stuttering equivalent* if they become equal after replacing every maximal block of consecutive equal letters by a single letter; two infinite paths are stuttering equivalent if their label words are. Let $\mathrm{ample}$ assign to each state a set of enabled actions satisfying the ample-set conditions of the base page: (A1) nonemptiness, (A2) dependency (along every path from $s$ in the full system, no action dependent on an action of $\mathrm{ample}(s)$ is executed before some action of $\mathrm{ample}(s)$), (A3) invisibility when $\mathrm{ample}(s)$ is a proper subset of the enabled actions, and (A4) the cycle condition. Let $TS_{\mathrm{red}}$ be the reduced system that explores from $s_0$ only ample transitions. Then every infinite path of $TS$ from $s_0$ is stuttering equivalent to some infinite path of $TS_{\mathrm{red}}$ from $s_0$, and conversely. Consequently, for every LTL formula $\varphi$ without the next operator, $TS \models \varphi$ if and only if $TS_{\mathrm{red}} \models \varphi$.

## Expansion

Given an infinite path of the full system, one constructs a path of the reduced system by repeatedly moving an ample action to the front. Action determinism makes the commuting argument meaningful: an action identifies its successor, so independent actions executed in either order reach the same state. If an action of $\mathrm{ample}(s)$ occurs in the rest of the given path, condition (A2) and independence allow permuting its first occurrence with the preceding actions; if none occurs, an action of $\mathrm{ample}(s)$, which is independent of all actions of the rest of the path, is inserted at the front. In both cases (A3) guarantees that the change only adds or removes stuttering steps of the label word. Condition (A4) says that an action that is enabled at a state of a cycle of the reduced system is offered by the ample set of some state of this cycle. It ensures that the construction cannot pass over the next step of the given path forever, so it converges to an infinite reduced path (a run of the reduced system itself may still ignore an action that is offered again and again); the absence of terminal states ensures that all paths considered are infinite. Stuttering invariance of next-free LTL then transfers satisfaction.

Key unstated prerequisites needed before this node is ready for formalization:

- Action-deterministic transition systems and independence of actions
- Stuttering equivalence of infinite label words
- Permutation of independent actions along infinite paths

## Depends on

- [Ample-set conditions for partial-order reduction](../../model-checking-algorithms/ample-set-conditions-for-partial-order-reduction.md)

## Proof depends on

- [Ample-set conditions for partial-order reduction](../../model-checking-algorithms/ample-set-conditions-for-partial-order-reduction.md)
- [LTL without next is invariant under stuttering](../../model-checking-algorithms/ltl-without-next-is-invariant-under-stuttering.md)

## Sources

- D. Peled, "All from one, one for all: on model checking using representatives", in *Computer Aided Verification (CAV '93)*, Lecture Notes in Computer Science 697, Springer (1993), 409–423, [doi:10.1007/3-540-56922-7_34](https://doi.org/10.1007/3-540-56922-7_34) (main reduction theorem).
