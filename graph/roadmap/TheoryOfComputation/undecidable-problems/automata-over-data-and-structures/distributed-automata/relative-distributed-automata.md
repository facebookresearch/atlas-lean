# Distributed automata relative to a class of graphs

A machine and a scheduler need only agree on a verdict on the graphs of a given class; outside it, their fair runs may disagree.

**Definition.** Let $\mathcal{C}$ be a class of $\Lambda$-[labeled graphs](labeled-graph.md), and let $A = (M, \Sigma)$ be a pair of a [distributed machine](dist-machine.md) $M$ over $\Lambda$ and a [scheduler](scheduler.md) $\Sigma$. The pair *satisfies the consistency condition on $\mathcal{C}$* when, for every $G \in \mathcal{C}$, either all [fair runs](is-fair-run.md) of $M$ on $G$ under $\Sigma$ are [accepting](is-accepting-run.md) or all are [rejecting](is-rejecting-run.md). In that case $A$ is a *$\mathcal{C}$-distributed automaton*: it *accepts* $G \in \mathcal{C}$ when all fair runs of $M$ on $G$ are accepting and *rejects* $G$ when all are rejecting, and its *language* $L(A) \subseteq \mathcal{C}$ is the set of graphs of $\mathcal{C}$ it accepts.

The four [parameters of a class](param-quad.md) read only the machine and the scheduler, so they apply to the pair: $A$ belongs to the class $xywz$ when $M$ has detection $x$ and acceptance $y$ and $\Sigma$ has selection $w$ and fairness $z$, exactly as for distributed automata.

A [distributed automaton with a scheduler](dist-auto.md) is a $\mathcal{G}$-distributed automaton, where $\mathcal{G}$ is the class of all graphs, so its machine and scheduler form a $\mathcal{C}$-distributed automaton for every class $\mathcal{C}$. The converse fails: the head-simulating automaton $A^H$ of the source's Lemma 5 is an $\mathrm{NLG}$-distributed automaton in the class $\mathtt{da\$f}$. A globally consistent automaton in that class has a constant answer on connected graphs of size at least two. For a halting simulation with threshold $n_0\ge3$, the numbered linear graphs of lengths $2$ and $n_0$ have opposite answers, excluding global consistency in this case.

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

Section 2.2 (pp. 4–5) requires agreement of the fair runs on each graph of the specified class. Footnote 4 (p. 8) applies this distinction to the machine-head simulator.

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering and printed page numbers are used and whose published numbering and text were not checked: Section 2.2, pp. 4–5, where the consistency condition on a class and the $\mathcal{C}$-distributed automaton are defined; Section 2.3, p. 5, where detection and acceptance concern the machine and selection and fairness the scheduler; and footnote 4 of Section 3.2, p. 8.
