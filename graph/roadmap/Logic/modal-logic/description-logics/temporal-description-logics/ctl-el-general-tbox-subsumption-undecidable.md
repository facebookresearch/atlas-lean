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
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Branching-time ALC with rigid roles is undecidable over general TBoxes](ctl-alc-general-tbox-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- Prove that the four logics with $\mathsf{EF},\mathsf{AF}$, with $\mathsf{EF},\mathsf{EX}$, with $\mathsf{EU}$ and with $\mathsf{EU}^{<}$ are non-convex: there are a TBox $\mathcal T$ and concepts $C,D_1,D_2$ with $\mathcal T\models C\sqsubseteq D_1\sqcup D_2$ but $\mathcal T\not\models C\sqsubseteq D_i$ for $i=1,2$ (used without proof in Gutiérrez-Basulto, Jung and Schneider, 2014, §4.1, Lemma 5 and Figure 1, PDF p. 5, citing Gutiérrez-Basulto, Jung and Lutz, 2012, *Complexity of branching temporal description logics*).
- Prove that the logic with $\mathsf{EF},\mathsf{EG}$ is non-convex, with witness $\mathcal T=\{C\sqsubseteq\mathsf{EF}(D\sqcap A),\ D\sqsubseteq\mathsf{EF}(C\sqcap A)\}$, $D_1=\mathsf{EF}(C\sqcap D)$ and $D_2=\mathsf{EG}\,\mathsf{EF}A$ (Gutiérrez-Basulto, Jung and Schneider, 2014, Appendix B, Lemma 16, PDF p. 13).
- Prove that the logic with $\mathsf{EF}^{<},\mathsf{EG}^{<}$ is non-convex, with witness $\mathcal T=\{C\sqsubseteq\mathsf{EF}^{<}B,\ B\sqsubseteq D\sqcap\mathsf{EG}^{<}D\}$, $D_1=\mathsf{EF}^{<}\mathsf{EF}^{<}B$ and $D_2=\mathsf{EG}^{<}D$ (Gutiérrez-Basulto, Jung and Schneider, 2014, Appendix B, Lemma 17, PDF pp. 13–14).
- Prove that satisfiability of a concept name with respect to a general TBox of branching-time $\mathcal{ALC}$ with $\mathsf{EF},\mathsf{AF}$ and rigid roles reduces to non-subsumption with respect to a general TBox of the $\mathsf{EF},\mathsf{AF}$ fragment of branching-time $\mathcal{EL}$ (Gutiérrez-Basulto, Jung and Schneider, 2014, Appendix B, Lemma 18 and its proof, PDF p. 14).
- Prove that, for each of the logics with $\mathsf{EF},\mathsf{EX}$, with $\mathsf{EU}$, with $\mathsf{EU}^{<}$, with $\mathsf{EF}^{<},\mathsf{EG}^{<}$ and with $\mathsf{EF},\mathsf{EG}$, satisfiability of a concept name with respect to a general TBox of the corresponding fragment of branching-time $\mathcal{ALC}$ with rigid roles reduces to non-subsumption with respect to a general TBox of that fragment of branching-time $\mathcal{EL}$ (stated without proof in Gutiérrez-Basulto, Jung and Schneider, 2014, Appendix B, after Lemma 18, PDF p. 14).

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 4–5 (§4, definition of subsumption; §4.1, Theorem 4, Lemma 5 and Figure 1) and pp. 13–14 (Appendix B, Lemmas 16–18 and the transfer to the other fragments).
