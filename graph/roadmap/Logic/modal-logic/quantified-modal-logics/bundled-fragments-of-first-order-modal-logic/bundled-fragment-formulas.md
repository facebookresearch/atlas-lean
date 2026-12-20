# Formulas of the bundled fragment B-FOML of first-order modal logic

The variables form a countable set $\mathsf{Var}$ and the predicate symbols a countable set $\mathbf{P}$, in which $\mathbf{P}_n \subseteq \mathbf{P}$ consists of the symbols of arity $n$. The vocabulary has no equality, no constants and no function symbols. The *bundled fragment* B-FOML of the [first-order modal language](../quantified-modal-logic-ql.md), in which every quantifier is followed by a modality, has the formulas

$$
\varphi ::= P(x_1 \cdots x_n) \mid \neg\varphi \mid (\varphi \wedge \varphi) \mid \exists x \Box \varphi \mid \forall x \Box \varphi ,
$$

where $x, x_1, \dots, x_n \in \mathsf{Var}$ and $P \in \mathbf{P}_n$. The symbols $\top$, $\bot$, $\vee$ and $\to$ are the usual abbreviations, and the dual bundles are $\forall x \Diamond \varphi = \neg \exists x \Box \neg\varphi$ and $\exists x \Diamond \varphi = \neg \forall x \Box \neg\varphi$. An occurrence of a variable is free or bound as in first-order logic, where $\exists x \Box$, $\forall x \Box$ and their duals count as quantifiers that bind $x$. $\mathrm{Fv}(\varphi)$ is the set of free variables of $\varphi$, and $\varphi$ is a *sentence* if $\mathrm{Fv}(\varphi) = \emptyset$.

## Remarks

The source's claims beyond the statement above. Definition 1 (p. 43:4) writes an atom as $P\overline{x}$, for a finite sequence $\overline{x}$ of variables, and the source treats $\exists x\Box$ and $\exists x\Diamond$ as quantifiers when it defines free and bound occurrences (p. 43:4). The page reads this as making $\exists x \Box$, $\forall x \Box$ and their duals bind $x$, since $\exists x \Diamond$ abbreviates $\neg\forall x\Box\neg$, and writes an atomic formula with $P \in \mathbf{P}_n$ as $P(x_1 \cdots x_n)$, as the truth clause of Definition 3 does (p. 43:5).

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](../quantified-modal-logic-ql.md)

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: the abstract, p. 43:1, and Section 2, Definition 1, p. 43:4.
