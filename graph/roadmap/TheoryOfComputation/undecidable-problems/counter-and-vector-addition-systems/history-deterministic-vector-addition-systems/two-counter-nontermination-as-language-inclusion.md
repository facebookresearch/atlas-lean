# Two-counter nontermination as language inclusion

From a deterministic two-counter Minsky machine $M$ one can construct two
$\varepsilon$-free history-deterministic two-counter VASS $A$ and $B$ with
the following property: $L(A)\subseteq L(B)$ if and only if the unique run of
$M$ from its initial state with both counters zero never reaches its halting
state. In the construction $L(B)\not\subseteq L(A)$: $B$ can accept a word
containing a fresh letter that $A$ cannot read.

The construction applies under both coverability and reachability acceptance;
the machine is taken to have both counters zero whenever it terminates.

## Proof idea

Both systems read the alleged operations of $M$. At a zero-test letter they
can follow the simulated test without changing the counter. If that counter
is positive, they can instead decrement it and enter an accepting sink. The
resolver chooses the sink when this alternative is enabled.

## Depends on

- [Two-register Minsky programs and their steps](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)

## Proof depends on

No additional proof prerequisites.

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5, Definition 12, p. 18:10, and §5.1, Lemma 14, Figure 5, its proof and the paragraph following it, pp. 18:11–18:12.
