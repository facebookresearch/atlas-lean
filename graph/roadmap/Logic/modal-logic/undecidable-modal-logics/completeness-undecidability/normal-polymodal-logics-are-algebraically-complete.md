# Every normal polymodal logic is complete with respect to Boolean algebras with operators

Let $I$ be a finite modal signature and let $L$ be a [normal modal logic](normal-polymodal-logic.md) in the signature $I$. Then $L$ is [complete with respect to](bao-completeness.md) the class of all [Boolean algebras with operators](boolean-algebra-with-unary-operators.md) for $I$: for every formula $\varphi$ of the signature, $\varphi \in L$ if and only if $\varphi$ is [valid](bao-validity.md) in every Boolean algebra with operators for $I$ in which every formula of $L$ is valid.

## Remarks

The source's claims beyond the statement above. Holliday and Litak call a normal modal logic $L$ complete for a class $\mathcal{X}$ of Boolean algebras with operators when every formula that follows from $L$ over $\mathcal{X}$ belongs to $L$, or equivalently when $L$ is the set of formulas valid in all algebras of some subclass of $\mathcal{X}$, and they extend these notions to polymodal languages in the evident way (§3, Definition 3.1 and the text before and after it, p. 11). They note that every normal modal logic coincides with the logic of a single algebra, its Lindenbaum–Tarski algebra, whose elements are the classes of formulas under provable equivalence in $L$ and whose operations are induced by the connectives and the modalities, and they treat this completeness theorem as one instance of a broader method (p. 11).

## Depends on

- [Normal polymodal logic](normal-polymodal-logic.md)
- [Completeness with respect to a class of modal algebras](bao-completeness.md)
- [Boolean algebra with unary modal operators](boolean-algebra-with-unary-operators.md)
- [Modal validity in a Boolean algebra with operators](bao-validity.md)

## Proof depends on

None.

## Sources

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 2019, pp. 487–535, [doi:10.1017/S1755020317000259](https://doi.org/10.1017/S1755020317000259); read as the authors' copy dated June 15, 2019, [arXiv:1809.07542v2](https://arxiv.org/abs/1809.07542v2), whose page numbers are used: §3, p. 11 (the consequence relation $\models_{\mathcal{X}}$, the polymodal extension, Definition 3.1, and the Lindenbaum–Tarski algebra).
