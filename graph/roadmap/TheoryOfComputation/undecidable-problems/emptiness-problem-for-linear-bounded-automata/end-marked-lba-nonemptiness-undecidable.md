# Nonemptiness for end-marked linear bounded automata is undecidable

The input to the decision problem is a finite description of an [end-marked linear bounded automaton](end-marked-linear-bounded-automaton.md) $A$, not a machine together with one word. Write $\Gamma$ for its tape alphabet, $\alpha$ and $\beta$ for its end markers, and $F$ for its set of accepting states.

**Theorem.** No algorithm decides, for every such $A$, whether there exists a word $x\in(\Gamma\setminus\{\alpha,\beta\})^*$ on which $A$ has a finite run from the initial configuration on $\alpha x\beta$ to a state in $F$. The empty word is among the possible inputs. The question asks for an accepting run, not just a halting run.

## Proof idea

Given an unrestricted Turing machine $M$ and a word $w$, construct a bounded machine that checks whether its input describes an accepting computation history of $M$ on $w$. It checks the initial configuration, each pair of adjacent configurations against the transition rules, and the accepting state in the last configuration. The candidate history is on the bounded machine's input tape. Some history passes exactly when $M$ accepts $w$, so deciding nonemptiness would decide the acceptance problem for unrestricted Turing machines.

## Depends on

- [End-marked linear bounded automaton](end-marked-linear-bounded-automaton.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Acceptance is undecidable (the coded form of the Turing-machine acceptance problem)](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-accepts.md)

## Sources

- P. Barceló, D. Figueira and L. Libkin, “Graph Logics with Rational Relations,” *Logical Methods in Computer Science* 9(3), paper 1 (2013), [arXiv:1304.4150v2](https://arxiv.org/abs/1304.4150v2), §5.1, p. 13, joint proof of Theorem 5.1 and Proposition 5.3 (nonemptiness for the two-end-marker model).
- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., §5.1, Theorem 5.10, pp. 223–224 (the computation-history reduction for LBA emptiness; a decider for nonemptiness decides emptiness by reversing its answer). Theorem 5.9 instead concerns acceptance on one specified input.
