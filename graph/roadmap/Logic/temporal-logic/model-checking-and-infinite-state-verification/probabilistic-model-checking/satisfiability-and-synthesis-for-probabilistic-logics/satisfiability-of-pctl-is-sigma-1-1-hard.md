# Satisfiability of PCTL is Σ¹₁-hard

Whether a formula of probabilistic computation tree logic has a model, a possibly infinite Markov chain, is $\Sigma^1_1$-hard, so beyond the arithmetical hierarchy, already when the only path connectives are $\mathbf{F}$ and $\mathbf{G}$; validity is $\Pi^1_1$-hard, and no effective sound and complete deductive system exists.

**Setting (Chodil and Kučera).** Formulas are those of [PCTL](../pctl.md) over a set of atomic propositions: state formulas $\varphi ::= a \mid \neg\varphi \mid \varphi_1 \wedge \varphi_2 \mid P(\Phi) \bowtie r$ and path formulas $\Phi ::= \mathbf{X}\varphi \mid \varphi_1\,\mathbf{U}\,\varphi_2 \mid \varphi_1\,\mathbf{U}^{k}\varphi_2$, with ${\bowtie} \in \{\geq, >, \leq, <, =, \neq\}$, $r \in [0,1]$ rational and $k \in \mathbb{N}$. They are interpreted over Markov chains $M = (S, \mathrm{Prob}, v)$ with a *finite or countably infinite* set of states $S$ ([discrete-time Markov chains](../discrete-time-markov-chains.md)), where $s \models P(\Phi) \bowtie r$ when the probability of the runs from $s$ satisfying $\Phi$ is $\bowtie r$. A formula $\varphi$ is *satisfiable* if $s \models \varphi$ for some state $s$ of some Markov chain, and *valid* if it holds in every state of every Markov chain. The *$\mathbf{F},\mathbf{G}$-fragment* allows only the path connectives $\mathbf{F}\varphi = \mathit{true}\,\mathbf{U}\,\varphi$ and $\mathbf{G}\varphi = \neg\mathbf{F}\neg\varphi$.

**Theorem (Chodil and Kučera).** The satisfiability problem for the $\mathbf{F},\mathbf{G}$-fragment of PCTL is $\Sigma^1_1$-hard, and the finite satisfiability problem (existence of a model with finitely many states) for this fragment is $\Sigma^0_1$-hard. Consequently, validity for the $\mathbf{F},\mathbf{G}$-fragment is $\Pi^1_1$-hard and finite validity is $\Pi^0_1$-hard (Theorem 8 of arXiv:2504.19207v2). Here a set of natural numbers is $\Sigma^1_1$-hard if every set definable by a formula $\exists f\, \forall n\, R(f, n, x)$ of second-order arithmetic, with $f$ ranging over functions $\mathbb N \to \mathbb N$ and $R$ recursive, many-one reduces to it, and $\Pi^1_1$-hard if its complement is $\Sigma^1_1$-hard; such sets are not in the arithmetical hierarchy.

PCTL does not have the small model property: some satisfiable formulas have no finite model. The undecidability of finite satisfiability of PCTL was shown earlier by the same authors ([finite satisfiability of PCTL is undecidable](finite-satisfiability-of-pctl-is-undecidable.md)). Satisfiability of the qualitative fragment, with probability constraints restricted to $=0$, $>0$, $=1$ and $<1$, is EXPTIME-complete, as the source recalls.

## Depends on

- [PCTL](../pctl.md)
- [Discrete-time Markov chains](../discrete-time-markov-chains.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on


- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Convex combinations of decrement images force containment](pctl-counter-region-closure.md)

## Expansion

The geometric part uses [the increment and decrement maps](pctl-counter-map-geometry.md) to encode a counter value $n$ by the probability pair $\mathrm{Inc}^n(z)$. The [counter region](pctl-counter-convex-region.md) gives the lower boundary through these orbit points. The [decrement-segment lemma](pctl-counter-decrement-segment.md) supports [Theorem 5](pctl-counter-region-closure.md): a countable set in the specified strip lies in $A(z)$ if each point outside $A(z)$ has its decrement image expressible as a convex combination of points of the set. A separate step is the Section 4 vertex argument: each orbit point is extreme in $A(z)$, so a probability average yielding that point must assign positive weight only to copies of that point.

The machine-side prerequisites are the definition in Section 2 and the simulation in Proposition 2 and Appendix A. An instruction tests one counter for zero to select the next label, then simultaneously increments or decrements each counter; decrement leaves zero unchanged. The simulation of standard Minsky machines must account for both hardness transfers: $\Sigma^1_1$-hardness of recurrence for nondeterministic simultaneous-update machines and $\Sigma^0_1$-hardness of boundedness for deterministic ones. Appendix A invokes Harel’s $\Sigma^1_1$-completeness of recurrent reachability for standard nondeterministic two-counter Minsky machines and Kuzmin, Sokolov, and Chalyy’s $\Sigma^0_1$-completeness of boundedness for standard deterministic two-counter Minsky machines. The boundedness completeness result needs its own page; Proposition 2 states hardness for the simultaneous-update variant.

The logical reduction requires the effective construction of $\varphi_{\mathcal M}$, including the formulas that enforce exact counter updates and zero tests, synchronize the two counters, and require recurrence (Sections 3, 5, and 6). Proposition 6 extracts a recurrent computation from a satisfying model, while Proposition 7 and Appendix D build a satisfying model from a recurrent computation. The elimination of the until operator in Appendix C is needed for the $\mathbf F,\mathbf G$ restriction. For the finite clause, the construction without the recurrence requirement must have a finite model exactly when the deterministic machine has a bounded computation; Appendix D uses eventual periodicity to fold a bounded computation into a finite model.

## Sources

- M. Chodil and A. Kučera, "The Satisfiability and Validity Problems for Probabilistic Computational Tree Logic are Highly Undecidable", in *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, Leibniz International Proceedings in Informatics 334, Schloss Dagstuhl, 2025, pp. 151:1–151:20, doi:[10.4230/LIPIcs.ICALP.2025.151](https://doi.org/10.4230/LIPIcs.ICALP.2025.151); read as arXiv:2504.19207v2 ([arXiv](https://arxiv.org/abs/2504.19207v2)), whose numbering is used (one global counter; Proposition 2 recalls the Minsky-machine facts): Definition 1 and Section 2, Section 4 (Inc, Dec, Lemma 3, $A(\vec z)$ with Figure 1, and Theorem 5), Propositions 6 and 7, Theorem 8 in Section 7, and the appendix on Minsky machines.
