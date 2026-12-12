# Clark completion of a normal program

Let $P$ be a [finite ground normal logic program](normal-logic-program.md) over a finite set $A$ of atoms. For a rule $a \leftarrow b_1, \dots, b_m, \mathrm{not}\ c_1, \dots, \mathrm{not}\ c_n$ write its body as the formula $b_1 \wedge \dots \wedge b_m \wedge \neg c_1 \wedge \dots \wedge \neg c_n$: negation as failure $\mathrm{not}$ in a rule body becomes classical negation $\neg$ in the formula. The *completion* of $P$ is the set of propositional formulas

$$a \leftrightarrow \bigvee_{\beta \in \mathrm{Bodies}(a)} \beta \qquad (a \in A),$$

where $\mathrm{Bodies}(a)$ is the set of bodies of the rules of $P$ with head $a$; an empty disjunction is false. Formulas are taken as their truth functions on sets of atoms, so equivalent formulas are identified. For example, the completion of $p \leftarrow \mathrm{not}\ q$, $q \leftarrow \mathrm{not}\ r$ is $p \leftrightarrow \neg q$, $q \leftrightarrow \neg r$, $r \leftrightarrow \bot$. The completion is due to K. L. Clark (1978).

## Expansion

Statement prerequisites:

- [Models of a normal logic program](models-of-a-normal-logic-program.md)
- [Normal logic program](normal-logic-program.md)

## Remarks

That every model of the completion is a model of the program follows from [the characterization by supported models](models-of-the-completion-are-the-supported-models.md). This is not part of the definition.

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.8, pp. 37–38: the translation that replaces negation as failure by classical negation, the completion $\Pi^{\mathrm{comp}}$ of a finite normal program over all atoms, the example (49), and the remark that every formula of $\Pi^\varphi$ is a propositional consequence of the completion.
- E. Erdem and V. Lifschitz, "Tight logic programs", arXiv:cs/0302038, 2003, <https://arxiv.org/abs/cs/0302038>, Section 3, p. 5: the completion $\mathrm{Comp}(\Pi, A)$ of a finite normal program for every atom $A$.
