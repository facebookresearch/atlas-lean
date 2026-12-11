# Normal modal logics with the universal modality

A normal modal logic with the universal modality is a set of formulas in a language with a relational box $\Box$ and a universal box $\forall$ that contains every propositional tautology, the $\mathbf{K}$ axioms for both boxes, the S5 axioms for $\forall$ and $\forall\varphi \to \Box\varphi$, and is closed under modus ponens, both necessitation rules and uniform substitution.

**The language.** Fix a set of propositional variables, of any size (it may be finite, or empty). Formulas are built from the variables and the constant $\bot$ by the implication $\varphi \to \psi$ and two unary operators $\Box$ and $\forall$. Negation $\neg\varphi$ abbreviates $\varphi \to \bot$, and the duals are $\Diamond\varphi = \neg\Box\neg\varphi$ and $\exists\varphi = \neg\forall\neg\varphi$; the other Boolean connectives are defined from $\to$ and $\bot$ as usual. A formula is a *propositional tautology* when it is true under every assignment of truth values to its variables and to its subformulas of the forms $\Box\psi$ and $\forall\psi$, each such input taking the same value at all of its occurrences. A *uniform substitution* replaces every variable simultaneously by a formula, inside both operators as well.

**The definition.** A set $L$ of formulas is a *normal modal logic with the universal modality* when it contains every propositional tautology and, for all formulas $\varphi$ and $\psi$, the formulas

$$
\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi), \quad \forall(\varphi \to \psi) \to (\forall\varphi \to \forall\psi), \quad \forall\varphi \to \varphi, \quad \forall\varphi \to \forall\forall\varphi, \quad \varphi \to \forall\exists\varphi, \quad \forall\varphi \to \Box\varphi,
$$

and when it is closed under modus ponens (from $\varphi \to \psi$ and $\varphi$ in $L$, $\psi$ is in $L$), the necessitation rules $\varphi / \Box\varphi$ and $\varphi / \forall\varphi$, and uniform substitution. The six axioms are required for all formulas $\varphi$ and $\psi$, not only for variables; with two distinct variables, the six axioms on those variables suffice ([Of variable axioms](of-variable-axioms.md)).

## Remarks

The source's claims beyond the statement above. On the two least logics (§2, p. 3): "$\mathsf{K}_u$ is the smallest normal modal logic with the universal modality. $\mathsf{K4}_u$ is the smallest normal modal logic with the universal modality that contains the extra axiom $\Box p \to \Box\Box p$." On validity (§2, p. 4): "A formula $\varphi$ is valid in a frame $\mathfrak{F}$, $\mathfrak{F} \models \varphi$ in symbols, if $\varphi$ is true at every point of every model based on $\mathfrak{F}$. The following facts are well known (see, for example, [Areces et al. 2000])", followed by Fact 2.1 (§2, p. 4): "$\mathsf{K}_u$ is the set of formulas that are valid in all frames. $\mathsf{K4}_u$ is the set of formulas that are valid in all transitive frames. The satisfiability problem is ExpTime-complete for $\mathsf{K}_u$, and PSpace-complete for $\mathsf{K4}_u$."

## Sources

- F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility problems for modal and description logics", *ACM Transactions on Computational Logic* 9(4):1–20, 2008, doi:10.1145/1380572.1380574; read as arXiv:cs/0609052v1, <https://arxiv.org/abs/cs/0609052v1>: Section 2, pp. 3–4, the definitions of $\mathcal{L}$, $\mathsf{K}_u$ and $\mathsf{K4}_u$, and Fact 2.1.
