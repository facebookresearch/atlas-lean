# Concepts of branching-time ALC and EL

A $\mathrm{CTL}_{\mathcal{ALC}}$ concept is built from a countably infinite set of concept names $A$ and a countably infinite set of role names $r$. The role names are partitioned into countably infinite sets of rigid and local names. The constructors combine [ALC concepts](../../alc-description-logic/concept.md) with the existential constructors of [CTL](../../../temporal-logic/computation-tree-logic/formula.md):

$$
C ::= \top \mid A \mid \neg C \mid C\sqcap D \mid \exists r.C
  \mid \mathsf{EX}\,C \mid \mathsf{EG}\,C \mid \mathsf E[C\,\mathsf U\,D].
$$

As in ALC, $\bot=\neg\top$, disjunction is the Boolean dual of conjunction, and $\forall r.C=\neg\exists r.\neg C$. In the notation of the CTL pages, the paper's $\mathsf E\Diamond$ and $\mathsf A\Box$ are [$\mathsf{EF}$](../../../temporal-logic/computation-tree-logic/exists-finally.md), $\mathsf{EF}\,C=\mathsf E[\top\,\mathsf U\,C]$, and [$\mathsf{AG}$](../../../temporal-logic/computation-tree-logic/forall-globally.md), $\mathsf{AG}\,C=\neg\mathsf{EF}\,\neg C$, respectively. The source's $\mathsf A\Diamond$ is written $\mathsf{AF}$, with the source's definition $\mathsf{AF}\,C=\neg\mathsf{EG}\,\neg C$. The source uses existential until as primitive; unlike the linked CTL grammar, it treats universal until as the abbreviation $\mathsf A[C\,\mathsf U\,D]=\neg\mathsf E[\neg D\,\mathsf U\,(\neg C\sqcap\neg D)]\sqcap\neg\mathsf{EG}\,\neg D$. The strict versions (superscript $<$) of existential until and $\mathsf{EG}$ apply $\mathsf{EX}$ before the non-strict operator: $\mathsf{EG}^{<}\,C=\mathsf{EX}\,\mathsf{EG}\,C$ and $\mathsf E[C\,\mathsf U^{<}\,D]=\mathsf{EX}\,\mathsf E[C\,\mathsf U\,D]$, with $\mathsf{EF}^{<}\,C=\mathsf{EX}\,\mathsf{EF}\,C$; moreover $\mathsf{AG}^{<}\,C=\neg\mathsf{EF}^{<}\,\neg C$ and $\mathsf{AF}^{<}\,C=\neg\mathsf{EG}^{<}\,\neg C$.

A displayed superscript on a logic lists the only temporal constructors of that fragment; in particular, it can list an operator that is an abbreviation in full $\mathrm{CTL}_{\mathcal{ALC}}$. The fragments of $\mathrm{CTL}_{\mathcal{ALC}}$ keep the Boolean and role constructors of ALC with only the selected temporal operators. In the fragments of $\mathrm{CTL}_{\mathcal{EL}}$, the non-temporal constructors are just names, $\top$, conjunction and existential role restriction; no negation, disjunction or universal role restriction is available. In every fragment, each selected temporal operator is a primitive of the fragment, with the meaning given by the source.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF pp. 2–3 (§2, grammar, abbreviations, strict operators and fragment notation) and pp. 4–5 (§4 and §4.1, the EL restriction and primitive temporal operators).
