# Emptiness of distributed automata with schedulers is undecidable for six of seven classes

Whether a distributed automaton in the Esparza–Reiter framework accepts some labelled graph is undecidable for every class except the weakest one, where it is trivially decidable.

**Theorem.** Let $xyz \in \{\mathtt d, \mathtt D\}\{\mathtt a, \mathtt A\}\{\mathtt f, \mathtt F\}$ with $xy \ne \mathtt{da}$. Given a Turing machine $T$, one can effectively construct an $xyz$-[distributed automaton](dist-auto.md) $A^T$ such that its [accepted language](accepted-language.md) $L(A^T)$ is nonempty if and only if $T$ halts on the blank tape. The emptiness problem for $xyz$-distributed automata is thus undecidable.

These are six of the [seven classes of distinct expressive power](dist-auto-seven-classes.md); for the remaining class $\mathtt{daf}$ the emptiness problem is trivially decidable.

The reduction puts the pieces together: the automaton for the intersection of a family-recognising automaton and a machine-simulating one is nonempty exactly when the machine halts.

## Depends on

- [Distributed automaton with a scheduler](dist-auto.md)
- [Membership in a class of distributed automata](in-class.md)
- [Accepted Language](accepted-language.md)
- [Distributed automata with schedulers collapse into seven classes of distinct expressive power](dist-auto-seven-classes.md)
- [Turing machines with a right-unbounded tape](turing-machines-with-a-right-unbounded-tape.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Distributed automata with schedulers are closed under intersection](closure-of-distributed-automata-under-intersection.md)
- [Numbered linear graphs are decided by a distributed automaton](deciding-numbered-linear-graphs.md)
- [A distributed automaton that simulates a machine on a numbered linear graph](simulating-a-machine-head-on-numbered-linear-graphs.md)
- [The halting problem is undecidable for multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Remarks

The source's claims beyond the statement above. "Since distributed automata are closed under intersection (Lemma 3), this means that the safety problem – given an automaton and a class $\mathcal{D}$ of “dangerous” graphs, does the automaton accept some graph of $\mathcal{D}$? – is undecidable whenever $\mathcal{D}$ is recognized by some automaton." (arXiv:2504.07339v1, Section 5).

## Expansion

The two lemmas above give the classes with $xy = \mathtt{DA}$, and the source lifts them in two steps. For $xy = \mathtt{dA}$, where an agent counts its neighbours but cannot detect their existence, Section 3.3 replaces numbered linear graphs by *numbered quasi-linear graphs* (its Definition 6) and the family-recognising automaton by the one of its Lemma 7, the head simulation of Lemma 5 carrying over; for $xy = \mathtt{Da}$ and for halting acceptance, Section 4 does the same with its own family and automaton. A good expansion gives those two families and their automata a page each, and states the step from the hierarchy of expressive power and Proposition 1 by which the constructions for the classes $xy\$f$ yield the classes $xyf$ and $xyF$; the lift to the $xyF$ classes uses that hierarchy (Appendix A.2.3: "By Proposition 1 and the hierarchy of expressive power"); the source does not spell out that this lift is effective, which Theorem 2's "effectively construct" needs, so a page for that step should either give it effectively or cite the source's reference [8] for it.

The reduction starts from halting on the blank tape, while the halting page linked above states halting of codes on inputs; the standard step between them — send a code and an input to a machine that writes the input on the blank tape and then runs the code — also deserves its own page.

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering is used and whose published numbering and text were not checked: the abstract, Section 2 (the models, their classes and Proposition 1), Section 3 (Theorem 2, Lemma 3 and the overall argument), Section 4 (the classes with halting acceptance) and the conclusion.
