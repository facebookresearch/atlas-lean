# Manna–Pnueli completeness of temporal proof rules for reactive programs

A finite set of temporal proof rules, combining invariance and well-founded response rules with auxiliary assertions, is complete relative to assertional validity for proving every linear temporal property of a fair reactive program.

**Theorem (Manna and Pnueli, 1991).** Consider fair transition systems with finitely many transitions and finitely many justice and compassion requirements on them, with a first-order assertion language over an expressive data domain, and linear temporal properties of their computations. Manna and Pnueli give proof rules for the classes of the safety–progress hierarchy: an invariance rule for $\Box p$, a well-founded response rule for $\Box (p \rightarrow \Diamond q)$ under justice and compassion, and rules for reactivity properties $\Box \Diamond p \rightarrow \Box \Diamond q$, together with a rule reducing an arbitrary temporal formula to these via deterministic $\omega$-automata. The resulting proof system is sound, and it is complete relative to the validity of first-order assertions over the domain: whenever a fair transition system satisfies a temporal property, there are first-order assertions and well-founded rankings proving it with these rules.

## Expansion

Completeness of the invariance rule takes the strongest invariant, the set of reachable states, which is expressible over an expressive domain. This uses that every finite initial segment of a run can be continued to a computation, so that a property $\Box p$ of all computations holds at every reachable state. For justice and compassion requirements on transitions it is true: there are finitely many of them, and whenever some of them are enabled, one that has waited longest can be served. For other fairness requirements it can fail. If a state where $p$ holds has a loop and also a step into an absorbing state where $p$ fails, and the requirement is that $p$ holds infinitely often, then $\Box p$ holds on every fair run but not at every reachable state; such a safety property has to be proved like the general properties below, with the fairness requirement. For response properties, completeness constructs a ranking function measuring the distance to fulfilment along helpful transitions, using the fairness requirements to show well-foundedness. General properties are handled by translating the temporal formula into a deterministic Streett automaton, composing it with the program, and applying the reactivity rule to the product.

Key unstated prerequisites needed before this node is ready for formalization:

- Fair transition systems with justice and compassion requirements
- Ranking functions over well-founded domains for response under fairness

## Depends on

None.

## Proof depends on

- [Cook's relative completeness theorem for Hoare logic](../../../ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/hoare-logic/cook-s-relative-completeness-theorem-for-hoare.md)
- [Safra–Piterman determinization of Büchi automata: state bound](../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)

## Sources

- Z. Manna and A. Pnueli, "Completing the temporal picture", Theoretical Computer Science 83(1) (1991), 97–130, [doi:10.1016/0304-3975(91)90041-Y](https://doi.org/10.1016/0304-3975%2891%2990041-Y) (Section 2 for fair transition systems; main completeness theorems).
