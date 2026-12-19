# Eliminating binary predicates from easy formulas preserves intuitionistic provability

Replacing every binary atom by an implication between two fresh unary atoms and a fresh nullary atom preserves intuitionistic provability for easy formulas. An easy formula can also be a binary atom.

A formula of the $(\forall, \to)$-fragment ([Mints hierarchy](mints-hierarchy-of-implicational-universal.md)) is *easy* when it is an atom, or when its target predicate (found by passing through universal quantifiers and taking the consequent of each implication) is unary or nullary and it is $\forall x\,\psi$ with $\psi$ easy or $\psi \to \vartheta$ with $\psi, \vartheta$ easy. Let $1$ and $2$ be fresh unary symbols and, for every binary symbol $P$, let $p$ be a fresh nullary symbol. The translation $\varphi \mapsto \overline{\varphi}$ sets $\overline{P(x, y)} = 1(x) \to 2(y) \to p$ for binary $P$, leaves unary and nullary atoms unchanged, and commutes with $\forall$ and $\to$.

**Lemma (Schubert, Urzyczyn and Zdanowski).** Let $\varphi$ and all formulas of a set $\Gamma$ be easy. Then $\overline{\Gamma} \vdash \overline{\varphi}$ if and only if $\Gamma \vdash \varphi$, in [intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md).

## Depends on

- [Mints hierarchy of implicational-universal formulas](mints-hierarchy-of-implicational-universal.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None.

## Proof sketch

The direction from $\Gamma \vdash \varphi$ to $\overline{\Gamma} \vdash \overline{\varphi}$ is immediate, since the translation commutes with the connectives. For the other direction, separate the binary atoms in the source context from the formulas with unary or nullary targets. Only the translations of those binary assumptions can end in the fresh symbol $p$, and the fresh unary premises force the arguments to match. This is Lemma 4.7. Lemma 4.8 then reflects provability by induction on long normal proofs and quasi-long eliminators.

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; numbers of arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 4.1: the definition of easy formulas and of the translation, Lemmas 4.6, 4.7 and 4.8, and the remark that the converse of Lemma 4.8 is obvious.
