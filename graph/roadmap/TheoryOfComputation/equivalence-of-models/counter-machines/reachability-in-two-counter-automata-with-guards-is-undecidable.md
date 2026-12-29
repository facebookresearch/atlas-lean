# Reachability in two-counter automata with guards is undecidable

The [reachability problem](counter-automata-with-guards.md) for $2$-counter automata is undecidable, even restricted to inputs $(\Gamma, t)$ in which every location other than $t$ is the source of some transition: no algorithm decides, given such a $2$-counter automaton $\Gamma = (L, \delta, l_0)$, whose transitions carry integer weights and lower and upper guards on the two counters, and such a location $t \in L$, whether some finite run of $\Gamma$, which starts at $l_0$ with both counters $0$, ends in $t$ with both counters $0$.

The page assumes that automata and locations are coded by natural numbers through a Gödel numbering that is computable in both directions, with weights and bounds written in binary, and that an input $(\Gamma, t)$ is coded by the pair of the codes under a computable pairing of natural numbers; a problem is *undecidable* when its set of codes of positive instances is not [decidable by a multi-stack machine](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Counter automata with guards and their reachability problem](counter-automata-with-guards.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](fixed-minsky-configuration-reachability-is-undecidable.md), the problem reduced from
- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md), whose instructions become guarded transitions
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The restriction to inputs in which every location other than $t$ has an outgoing transition, and the proof, are derived here. A good expansion states the reduction as a page of its own: for the fixed Minsky program and starting configuration of the fixed-configuration problem and a target configuration $\mathfrak b$, a $2$-counter automaton with guards, computable from $\mathfrak b$, that reaches its target location with both counters $0$ exactly when the program reaches $\mathfrak b$.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, "Careful autonomous agents in environments with multiple common resources", in *Proceedings of the Second Workshop on Agents and Robots for reliable Engineered Autonomy (AREA 2022)*, Electronic Proceedings in Theoretical Computer Science 362, pp. 3–14, 2022, doi:10.4204/EPTCS.362.3; read as arXiv:2207.09707v1, the proceedings' typeset version with its page numbers. It supplies the definitions and states the lemma without proof (Section 3.1, Lemma 3 and the sentence before it, p. 8); the restriction to inputs in which every location other than $t$ has an outgoing transition and the proof are derived here.
- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, cited by the first source for two-counter machines (not read; unverified).
