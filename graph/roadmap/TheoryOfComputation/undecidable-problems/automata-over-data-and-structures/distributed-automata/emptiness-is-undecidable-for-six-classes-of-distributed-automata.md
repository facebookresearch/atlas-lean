# Emptiness of distributed automata with schedulers is undecidable for six of seven classes

Whether a distributed automaton in the Esparza–Reiter framework accepts some labeled graph is undecidable for every class except the weakest one.

**Theorem.** Let $xyz \in \{\mathtt d, \mathtt D\}\{\mathtt a, \mathtt A\}\{\mathtt f, \mathtt F\}$ with $xy \ne \mathtt{da}$, and read $xyz$ as the [class with liberal selection](liberal-quad.md) $xysz$. Given a [Turing machine with a right-unbounded tape](../../../turing-machines/single-tape/turing-machines-with-a-right-unbounded-tape.md) $T$, one can effectively construct a [distributed automaton](dist-auto.md) $A^T$ [in the class](in-class.md) $xysz$ such that its [accepted language](accepted-language.md) $L(A^T)$ is nonempty if and only if $T$ halts on the blank tape. The emptiness problem for distributed automata in the class $xysz$ is thus undecidable.

These are six of the [seven classes of distinct expressive power](dist-auto-seven-classes.md). For the remaining class $\mathtt{daf}$ the emptiness problem is decidable: a $\mathtt{daf}$-distributed automaton accepts all graphs or none, so it suffices to check whether it accepts the graph with one node and no edges (the source's footnote 1, p. 3).

The reduction puts the pieces together: the automaton for the intersection of a family-recognizing automaton and a machine-simulating one is nonempty exactly when the machine halts. For the classes $\mathtt{DA}z$, the source first lifts the head-simulating automaton of the $\mathtt{da\$f}$ class to the class $\mathtt{DA\$f}$, so that both automata of the intersection lie in one class.

## Depends on

- [Class with liberal selection](liberal-quad.md)
- [Distributed automaton with a scheduler](dist-auto.md)
- [Membership in a class of distributed automata](in-class.md)
- [Accepted Language](accepted-language.md)
- [Turing machines with a right-unbounded tape](../../../turing-machines/single-tape/turing-machines-with-a-right-unbounded-tape.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Distributed automata with schedulers are closed under intersection](closure-of-distributed-automata-under-intersection.md)
- [Numbered linear graphs are decided by a distributed automaton](deciding-numbered-linear-graphs.md)
- [A distributed automaton that simulates a machine on a numbered linear graph](simulating-a-machine-head-on-numbered-linear-graphs.md)
- [Distributed automata with schedulers collapse into seven classes of distinct expressive power](dist-auto-seven-classes.md)
- [The halting problem is undecidable for multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Remarks

The source's convention on three-letter classes, Section 1, p. 2: "we can often omit the selection parameter when referring to an equivalence class $xyz \in \{d, D\}\{a, A\}\{f, F\}$, implicitly meaning $xysz$", repeated in Section 2.3, p. 5: "Recall that $xyz$ implicitly means $xysz$."

The source's reason for the class $\mathtt{daf}$, footnote 1, p. 3: "Since a daf-distributed automaton either accepts all graphs or no graph, emptiness can be decided by checking whether the automaton accepts, e.g., the graph with one node and no edges, which is easy."

The source's claims beyond the statement above. "Since distributed automata are closed under intersection (Lemma 3), this means that the safety problem – given an automaton and a class $\mathcal{D}$ of “dangerous” graphs, does the automaton accept some graph of $\mathcal{D}$? – is undecidable whenever $\mathcal{D}$ is recognized by some automaton." (Section 5, p. 13.)

## Expansion

Lemmas 4 and 5, with the closure lemma, give the classes with $xy = \mathtt{DA}$; the source treats the other two pairs separately. For $xy = \mathtt{dA}$, an agent can detect whether some neighbor is in a given state but cannot count such neighbors ([existence detection](is-existence-detection.md)). Numbered linear graphs are then out of reach: in the class $\mathtt{dA\$f}$, two copies of the origin attached to the second node always share a state, so the second node cannot tell one left neighbor from two (Section 3.3, p. 8). Section 3.3 therefore replaces numbered linear graphs by *numbered quasi-linear graphs* (its Definition 6) and the family-recognizing automaton by the one of its Lemma 7, the head simulation of Lemma 5 carrying over. For $xy = \mathtt{Da}$ (counting detection with halting acceptance), Section 4 does the same with its own family and automaton. A good expansion gives those two families and their automata a page each.

Three steps of the proof also deserve their own pages:

- lifting the head-simulating automaton from the class $\mathtt{da\$f}$ to the class $\mathtt{DA\$f}$ before the intersection, which the source justifies "by the hierarchy of expressive power" (Appendix A.2.3, p. 23); that hierarchy is proved in its reference [8] for distributed automata rather than for relative ones, so a page for this step should give it for $\mathrm{NLG}$-distributed automata;
- the step from the classes $xy\$f$ to the classes $xyf$ and $xyF$ by Proposition 1 and the hierarchy of expressive power (Section 3, p. 6, and Appendix A.2.3, p. 23: "By Proposition 1 and the hierarchy of expressive power"); Theorem 2's "effectively construct" needs this step to be effective, which the source attributes to its reference [8] ("Notably, all proofs of equivalence are constructive", Section 1, p. 2), so a page for it should either give it effectively or cite [8] for it;
- halting on the blank tape: the reduction starts from it, while the halting page linked above states halting of codes on inputs. The closer starting point is the [undecidability of halting for single-tape machines](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md), which still needs the step to the blank tape (a machine that writes its input on the blank tape and then runs the code) and the step to a tape unbounded only to the right.

The source's reference [8] is J. Esparza and F. Reiter, "A classification of weak asynchronous models of distributed computing", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, 10:1–10:16, doi:[10.4230/LIPIcs.CONCUR.2020.10](https://doi.org/10.4230/LIPIcs.CONCUR.2020.10); the source cites its Lemma 3 (5) and Theorem 5 for Proposition 1.

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering and printed page numbers are used and whose published numbering and text were not checked: the abstract; Section 1, p. 2 (the convention on three-letter classes) and footnote 1, p. 3; Section 2, pp. 4–5 (the models, their classes and Proposition 1); Section 3, pp. 5–6 (Theorem 2, Lemma 3 and the overall argument); Appendix A.2.3, p. 23; Section 4 (the classes with halting acceptance); and Section 5, p. 13.
