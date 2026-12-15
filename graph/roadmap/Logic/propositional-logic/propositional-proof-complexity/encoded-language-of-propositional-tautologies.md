# The language of encoded propositional tautologies

Fix an encoding $e$ of finite propositional formulas by words over an alphabet $\Delta$. Formulas have natural-number atoms, a distinguished falsum atom, and binary conjunction, disjunction and implication; there are no binders. The tautology language consists of exactly the words $e(\varphi)$ for which every Boolean valuation sending falsum to false makes $\varphi$ true. A word outside the image of the encoder is not a member, even if the decoder accepts it.

## Sources

- [`Cslib.Complexity.tautologyLanguage`](https://github.com/facebookresearch/atlas-lean/blob/f93c474d27bdd7e69a0ac8634d4f209b85928d84/CSLibExt/Logics/Propositional/CookReckhowProperties.lean#L42-L44).
- S. A. Cook and R. A. Reckhow, [“The Relative Efficiency of Propositional Proof Systems”](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf), *Journal of Symbolic Logic* 44 (1979), 36–50, §1, pp. 37–38 (TAUT and truth under every assignment). The displayed encoding convention and distinguished falsum atom specify the particular language used here.
