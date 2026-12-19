# State Recurrence is Σ¹₁-complete

Deciding whether a nondeterministic machine can keep returning to a given state forever is the standard analytical complete problem that the aperiodic domino problem is reduced from.

**Theorem.** The [State Recurrence](state-recurrence-problem.md) problem, whose input is a nondeterministic Turing machine $\mathcal{M}$ together with one of its states $q_0$, and whose question is whether $\mathcal{M}$ has a run on the empty input in which $q_0$ is visited infinitely often, is [$\Sigma^1_1$-complete](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md) under many-one reductions.

## Depends on

- [The State Recurrence problem](state-recurrence-problem.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for what Harel's proof of this completeness rests on, which the graph does not state: the normal form for $\Sigma^1_1$ sets, that a set is $\Sigma^1_1$ exactly when it many-one reduces to the question whether a given recursive tree has an infinite path (Kleene); and Harel's transformation from such trees to machines, which carries an infinite path to a run visiting $q_0$ infinitely often and back. Membership of State Recurrence in $\Sigma^1_1$ is the easy direction, by quantifying over the run.

Harel's Corollary 6.2 is the start-state form. He puts it as the $\Pi^1_1$-completeness (Lemma 6.1 and Corollary 6.2) of the set $C$ of "(notations for) NTMs, which on a blank tape admit no infinite computations that infinitely often enter the start state $q_0$", and then uses it "in the form that states that the following decision problem is $\Sigma^1_1$-complete": "C1: Given $M$, does $M$, when started on a blank tape, admit an infinite computation that reenters its start state $q_0$ infinitely often?" (Harel's $q_0$ is the start state, written $q_{\mathrm{start}}$ on these pages.) The form stated here lets $q_0$ be any state, which is how Callard and Hellouin de Menibus state it, citing that corollary. The two reduce to each other: hardness for the general form follows from the start-state case by taking $q_0 = q_{\mathrm{start}}$, and membership is the same quantification over runs either way.

## Sources

- D. Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1):224–248, 1986, doi:[10.1145/4904.4993](https://doi.org/10.1145/4904.4993): Section 6, p. 233, Lemma 6.1, Corollary 6.2 and the problem C1.
- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Theorem 7, which states the general form, citing Harel's Corollary 6.2.
