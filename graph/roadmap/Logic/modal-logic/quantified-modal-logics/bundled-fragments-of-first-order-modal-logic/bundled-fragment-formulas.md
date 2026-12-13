# Formulas of the bundled fragment B-FOML of first-order modal logic

Let $\mathsf{Var}$ be a countable set of variables and $\mathbf{P}$ a countable set of predicate symbols, with $\mathbf{P}_n \subseteq \mathbf{P}$ the set of predicate symbols of arity $n$. The vocabulary has no equality, no constants and no function symbols. The *bundled fragment* B-FOML of the [first-order modal language](../quantified-modal-logic-ql.md), in which every quantifier is followed by a modality, has the formulas

$$
\varphi ::= P(x_1 \cdots x_n) \mid \neg\varphi \mid (\varphi \wedge \varphi) \mid \exists x \Box \varphi \mid \forall x \Box \varphi ,
$$

where $x, x_1, \dots, x_n \in \mathsf{Var}$ and $P \in \mathbf{P}_n$. The symbols $\top$, $\bot$, $\vee$ and $\to$ are defined in the standard way, and the dual bundles are $\forall x \Diamond \varphi = \neg \exists x \Box \neg\varphi$ and $\exists x \Diamond \varphi = \neg \forall x \Box \neg\varphi$. Free and bound occurrences of variables are defined as in first-order logic, with $\exists x \Box$, $\forall x \Box$ and their duals read as quantifiers binding $x$. $\mathrm{Fv}(\varphi)$ is the set of free variables of $\varphi$, and $\varphi$ is a *sentence* if $\mathrm{Fv}(\varphi) = \emptyset$.

## Remarks

The source writes: "Let Var be a countable set of variables, and $\mathbf{P}$ be a countable set of predicate symbols, with $\mathbf{P}_n \subseteq \mathbf{P}$ denoting the set of all predicate symbols of arity $n$. We use $\overline{x}$ to denote a finite sequence of variables in Var. We only consider the "pure" first order unimodal logic: that is, the vocabulary is restricted to Var (no equality and no constants and no function symbols)." and "Definition 1. Given Var and $\mathbf{P}$, the bundled fragment of FOML denoted by B-FOML is defined as follows: $\varphi ::= P\overline{x} \mid \neg\varphi \mid (\varphi \wedge \varphi) \mid \exists x\Box\varphi \mid \forall x\Box\varphi$ where $x \in$ Var, $P \in \mathbf{P}$." (p. 43:4). It continues: "$\top, \bot, \vee, \to$ are defined in the standard way. $\forall x\Diamond\varphi = \neg\exists x\Box\neg\varphi$ is the dual of $\exists x\Box\varphi$, and $\exists x\Diamond\varphi = \neg\forall x\Box\neg\varphi$ is the dual of $\forall x\Box\varphi$." and "The free and bound occurrences of variables are defined as in first-order logic, by viewing $\exists x\Box$ and $\exists x\Diamond$ as quantifiers. We denote $\mathsf{Fv}(\varphi)$ as the set of free variables of $\varphi$. [...] A formula is said to be a sentence if it contains no free variables." (p. 43:4). The abstract describes the fragment as the one "where a first-order quantifier is always followed by a modality when occurring in the formula" (p. 43:1). The page reads the clause on free and bound variables as making $\exists x \Box$, $\forall x \Box$ and their duals bind $x$, since $\exists x \Diamond$ abbreviates $\neg\forall x\Box\neg$, and writes an atomic formula with $P \in \mathbf{P}_n$ as $P(x_1 \cdots x_n)$, as the truth clause of Definition 3 does (p. 43:5).

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](../quantified-modal-logic-ql.md)

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: the abstract, p. 43:1, and Section 2, Definition 1, p. 43:4.
