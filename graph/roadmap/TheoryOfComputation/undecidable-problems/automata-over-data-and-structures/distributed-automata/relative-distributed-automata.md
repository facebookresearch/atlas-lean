# Distributed automata relative to a class of graphs

A machine and a scheduler need only agree on a verdict on the graphs of a given class; outside it, their fair runs may disagree.

**Definition.** Let $\mathcal{C}$ be a class of $\Lambda$-[labeled graphs](labeled-graph.md), and let $A = (M, \Sigma)$ be a pair of a [distributed machine](dist-machine.md) $M$ over $\Lambda$ and a [scheduler](scheduler.md) $\Sigma$. The pair *satisfies the consistency condition on $\mathcal{C}$* when, for every $G \in \mathcal{C}$, either all [fair runs](is-fair-run.md) of $M$ on $G$ under $\Sigma$ are [accepting](is-accepting-run.md) or all are [rejecting](is-rejecting-run.md). In that case $A$ is a *$\mathcal{C}$-distributed automaton*: it *accepts* $G \in \mathcal{C}$ when all fair runs of $M$ on $G$ are accepting and *rejects* $G$ when all are rejecting, and its *language* $L(A) \subseteq \mathcal{C}$ is the set of graphs of $\mathcal{C}$ it accepts.

The four [parameters of a class](param-quad.md) read only the machine and the scheduler, so they apply to the pair: $A$ belongs to the class $xywz$ when $M$ has detection $x$ and acceptance $y$ and $\Sigma$ has selection $w$ and fairness $z$, exactly as for distributed automata.

A [distributed automaton with a scheduler](dist-auto.md) is a $\mathcal{G}$-distributed automaton, where $\mathcal{G}$ is the class of all graphs, so its machine and scheduler form a $\mathcal{C}$-distributed automaton for every class $\mathcal{C}$. The converse fails: the head-simulating automaton $A^H$ of the source's Lemma 5 is an $\mathrm{NLG}$-distributed automaton in the class $\mathtt{da\$f}$, whose distributed automata accept all graphs or none; when the simulated machine halts with threshold $n_0 > 1$, $A^H$ accepts some numbered linear graphs and rejects others, so its machine and scheduler are not consistent on all graphs.

## Depends on

- [Labeled Graph](labeled-graph.md)
- [Distributed machine](dist-machine.md)
- [Scheduler](scheduler.md)
- [Is Fair Run](is-fair-run.md)
- [Is Accepting Run](is-accepting-run.md)
- [Is Rejecting Run](is-rejecting-run.md)
- [Parameters of a class of distributed automata](param-quad.md)

## Proof depends on

None.

## Remarks

The source's definition, Section 2.2, pp. 4–5: "A pair $A = (M, \Sigma)$ consisting of a distributed machine $M$ and a scheduler $\Sigma$ satisfies the consistency condition on a class of graphs $\mathcal{C}$ iff for every given graph $G \in \mathcal{C}$, either all fair runs of $M$ on $G$ are accepting or all are rejecting. Intuitively, whether $M$ accepts $G \in \mathcal{C}$ does not depend on which fair run we consider. In this case, we call $A$ a $\mathcal{C}$-distributed automaton and say that $A$ accepts $G$ or $A$ rejects $G$, respectively. $L(A) \subseteq \mathcal{C}$ denotes the language of $\Lambda$-labelled graphs accepted by $A$. A distributed automaton is a $\mathcal{G}$-distributed automaton, where $\mathcal{G}$ denotes the set of all graphs." Its footnote 4, p. 8: "Note that Lemma 5 does not constitute a contradiction to $\mathtt{da\$f}$-distributed automata having trivial expressive power, as $A^H$ is only an NLG-distributed automaton, not a distributed automaton."

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering and printed page numbers are used and whose published numbering and text were not checked: Section 2.2, pp. 4–5, where the consistency condition on a class and the $\mathcal{C}$-distributed automaton are defined; Section 2.3, p. 5, where detection and acceptance concern the machine and selection and fairness the scheduler; and footnote 4 of Section 3.2, p. 8.
