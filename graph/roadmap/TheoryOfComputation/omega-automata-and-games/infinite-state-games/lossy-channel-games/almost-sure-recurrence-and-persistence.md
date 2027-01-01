# Almost-sure recurrence with persistence on one lossy channel is undecidable

Consider a [nondeterministic probabilistic lossy channel system](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/qualitative-objectives-for-probabilistic-lossy.md) with one unbounded FIFO channel. Its sets of locations $Q$, messages and rules are finite. A rule specifies a source and a target location and either sends a message to the tail, receives a specified message from the head or leaves the channel unchanged. At the source location the rule is enabled unless it requests a message that is not at the head. Each location has at least one outgoing rule other than a receive.

A deterministic scheduler chooses an enabled rule using the entire finite history of configurations (locations and channel contents), with no memory bound. After the rule takes effect, each message then in the channel is independently lost with the same fixed rational probability $\tau \in (0,1)$ at every step.

**Lemma (Baier, Bertrand and Schnoebelen).** Given such a system, an initial location $q \in Q$ and sets $A,B \subseteq Q$, it is undecidable whether some scheduler, starting at $q$ with the channel empty, gives probability one to the event that the run visits $B$ infinitely often and stays in $A$ from some point onwards. In LTL the event is $\Box\Diamond B \wedge \Diamond\Box A$.

## Depends on

- [Qualitative Büchi and Streett objectives for probabilistic lossy channel systems](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/qualitative-objectives-for-probabilistic-lossy.md) (system and scheduler definitions)
- [Satisfaction of LTL formulas on runs](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Testing for unbounded channel lengths with alternating reset markers](alternating-markers-for-repeated-channel-tests.md), for a reduction using two fresh letters instead of the original cleaning gadget.
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

Check the source for the undecidability of boundedness of the reachable channel lengths for one lossy channel starting empty, with individual losses allowed at any position. To follow the original reduction instead, also check the cleaning gadget guarantee (Lemma 5.2) for every input word over the original message alphabet.

## Sources

- C. Baier, N. Bertrand and P. Schnoebelen, *Verifying nondeterministic probabilistic channel systems against ω-regular linear-time properties*, ACM Transactions on Computational Logic 9(1), article 5, 2007, doi:10.1145/1297658.1297663. Read in arXiv:cs/0511023v3: Section 2 (rules, Remark 2.1, loss probabilities and schedulers), Section 5.1 (Lemma 5.2), Section 5.3.1 (the single channel after Theorem 5.7) and Section 5.3.2 (Lemma 5.12 and Figure 7, pp. 25–26).
