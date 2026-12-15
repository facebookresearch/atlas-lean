# Subsumption over general TBoxes is undecidable in several branching-time EL fragments

Allow rigid roles in branching-time $\mathcal{EL}$. For each row below, fix the indicated temporal constructors and no others. Given concepts $C,D$ and a finite general TBox $\mathcal T$ of that fragment, it is undecidable whether $\mathcal T\models C\sqsubseteq D$, that is, whether $C^{\mathcal I,w}\subseteq D^{\mathcal I,w}$ at every time node $w$ of every temporal model $\mathcal I$ of $\mathcal T$.

- $\mathsf{EF}$ and $\mathsf{AF}$;
- $\mathsf{EF}$ and $\mathsf{EX}$;
- existential until $\mathsf{EU}$ alone;
- strict existential until $\mathsf{EU}^{<}$ alone;
- $\mathsf{EF}^{<}$ and $\mathsf{EG}^{<}$;
- $\mathsf{EF}$ and $\mathsf{EG}$.

These are the six fragments of Theorem 4. The superscript $<$ is the strict convention of the [concept syntax](ctl-dl-concept.md).

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [TBox semantics and subsumption](ctl-dl-tbox.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Branching-time ALC with rigid roles is undecidable over general TBoxes](ctl-alc-general-tbox-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The paper reduces from satisfiability over general TBoxes in the corresponding ALC fragments. Its two strictness regimes use Theorem 2 as their starting point. In each EL fragment, a non-convexity witness lets inclusions simulate disjunction; the constructions in Appendix B then turn the resulting satisfiability problem into non-subsumption. A further expansion should give the fragment-specific non-convexity lemmas (Lemma 5, Figure 1 and Appendix B) and the reductions that eliminate disjunction and turn satisfiability into non-subsumption (Appendix B, especially Lemma 18 and the discussion following it).

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 4–5 (§4, definition of subsumption; §4.1, Theorem 4, Lemma 5 and Figure 1) and pp. 13–14 (Appendix B, Lemmas 16–18 and the transfer to the other fragments).
