# The State Recurrence problem

State Recurrence asks whether a nondeterministic machine can keep coming back to a given state forever.

**Definition.** Let $\mathcal{M}$ be a nondeterministic Turing machine, given by its finite state set, one state $q_{\mathrm{start}}$ of it as the initial state, its finite tape alphabet with a blank symbol and its transition relation, and let $q_0$ be one of its states, $q_{\mathrm{start}}$ included. A *run* of $\mathcal{M}$ on the empty input is a maximal sequence of configurations that starts in the state $q_{\mathrm{start}}$ on the all-blank tape and in which each configuration follows from the previous one by a transition of $\mathcal{M}$; the run *visits* $q_0$ at a step when the configuration there carries the state $q_0$. The *State Recurrence* problem takes as input such a pair $(\mathcal{M}, q_0)$, written down as a finite object, and asks whether $\mathcal{M}$ has a run on the empty input that visits $q_0$ infinitely often. Only runs on the empty input are considered, and a run that visits $q_0$ infinitely often is in particular infinite.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: the statement of Theorem 7, which poses the problem in this form.
