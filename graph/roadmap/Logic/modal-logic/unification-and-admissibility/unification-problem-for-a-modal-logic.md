# Unification problem for a modal logic

The unification problem for a modal logic $L$ asks, given a formula $\varphi$, whether some substitution $\sigma$ of formulas for the propositional variables makes $\sigma(\varphi)$ a theorem of $L$. Such a $\sigma$ is a unifier of $\varphi$ in $L$.

Let $L$ be a logic, viewed as a set of formulas closed under uniform substitution, in a modal language whose formulas are generated from atoms (propositional variables, and fixed atoms such as nominals) and $\bot$ by implication and boxes $\Box_m$ indexed by a set of modalities $m$; the [basic modal language](../kripke-semantics/formula.md) is the case of one modality. A *substitution* is a map $\sigma$ from the propositional variables to formulas of the same language, extended homomorphically to all formulas; nominals and other non-variable atoms, when the language has them, are left unchanged. A formula $\varphi$ is *unifiable* in $L$ when there is a substitution $\sigma$ with $\sigma(\varphi) \in L$, and the *unification problem* for $L$ is the decision problem

$$
\text{given } \varphi, \text{ is there a substitution } \sigma \text{ with } \sigma(\varphi) \in L\,?
$$

For a description logic the same question, posed for two concepts $C$ and $D$ and asking for a substitution of concepts for concept variables that makes $\sigma(C)$ and $\sigma(D)$ equivalent, is called *concept unification*; under the usual translation it is unification of $C \leftrightarrow D$ in the corresponding multimodal logic.

## Sources

- F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility problems for modal and description logics", *ACM Transactions on Computational Logic* 9(4):1–20, 2008, doi:10.1145/1380572.1380574; read as arXiv:cs/0609052v1, <https://arxiv.org/abs/cs/0609052v1>: the definition of the unification problem in Section 2, its extension to nominals in Section 4, and concept unification in Section 5.
