# Every normal polymodal logic is complete with respect to Boolean algebras with operators

Let $I$ be a finite modal signature and let $L$ be a [normal modal logic](normal-polymodal-logic.md) in the signature $I$. Then $L$ is [complete with respect to](bao-completeness.md) the class of all [Boolean algebras with operators](boolean-algebra-with-unary-operators.md) for $I$: for every formula $\varphi$ of the signature, $\varphi \in L$ if and only if $\varphi$ is [valid](bao-validity.md) in every Boolean algebra with operators for $I$ in which every formula of $L$ is valid.

## Remarks

The source states: "Definition 3.1. Let $\mathcal{X}$ be a class of $\kappa$-baos and $L$ a normal modal logic in a language with $\kappa$ modal operators. We say that $L$ is $\mathcal{X}$-complete if for all formulas $\varphi$, we have $\varphi \in L$ iff $L \models_{\mathcal{X}} \varphi$. Otherwise $L$ is $\mathcal{X}$-incomplete." and "Equivalently, $L$ is $\mathcal{X}$-complete if $L$ is the logic of some class $\mathcal{K} \subseteq \mathcal{X}$, i.e., $L$ is exactly the set of formulas validated by all baos in $\mathcal{K}$." It continues: "Each normal modal logic $L$ is the logic of a bao: the Lindenbaum-Tarski algebra of $L$, whose elements are the equivalence classes of modal formulas under the relation defined by $\varphi \sim \psi$ iff $\varphi \leftrightarrow \psi \in L$, and whose operations are defined in the obvious way: $-[\varphi] = [\neg\varphi]$, $[\varphi] + [\psi] = [\varphi \vee \psi]$, and $f_i([\varphi]) = [\Diamond_i \varphi]$. This general algebraic completeness theorem via Lindenbaum-Tarski algebras can be seen as a special case of an even more general approach" (p. 11). There "$\Sigma \models_{\mathcal{X}} \varphi$ iff for every $\mathfrak{A} \in \mathcal{X}$, if $\mathfrak{A} \models \sigma$ for all $\sigma \in \Sigma$, then $\mathfrak{A} \models \varphi$." and "All of the notions above extend to interpreting a polymodal language with $\kappa$ modal operators in $\kappa$-baos in the obvious way." (p. 11).

## Depends on

- [Normal polymodal logic](normal-polymodal-logic.md)
- [Completeness with respect to a class of modal algebras](bao-completeness.md)
- [Boolean algebra with unary modal operators](boolean-algebra-with-unary-operators.md)
- [Modal validity in a Boolean algebra with operators](bao-validity.md)

## Proof depends on

None.

## Sources

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 2019, pp. 487–535, [doi:10.1017/S1755020317000259](https://doi.org/10.1017/S1755020317000259); read as the authors' copy dated June 15, 2019, [arXiv:1809.07542v2](https://arxiv.org/abs/1809.07542v2), whose page numbers are used: §3, p. 11 (the consequence relation $\models_{\mathcal{X}}$, the polymodal extension, Definition 3.1, and the Lindenbaum–Tarski algebra).
