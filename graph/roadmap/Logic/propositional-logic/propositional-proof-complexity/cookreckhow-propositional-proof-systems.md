# Cook–Reckhow propositional proof systems

Fix finite proof and output alphabets $\Gamma$ and $\Delta$, bit encodings of their symbols, and a formula encoding $e$ over $\Delta$. A propositional proof system is a [Cook–Reckhow system](proof-systems-for-a-language.md) with proof words in $\Gamma^*$ and range exactly [the language of encoded tautologies](encoded-language-of-propositional-tautologies.md). Thus its polynomial-time map outputs only encoded tautologies, and every encoded tautology has a preimage. This definition imposes no polynomial bound on the length of a shortest proof and no efficiency requirement on $e$ itself.

## Sources

- [`Cslib.Complexity.PropositionalProofSystem`](https://github.com/facebookresearch/atlas-lean/blob/f93c474d27bdd7e69a0ac8634d4f209b85928d84/CSLibExt/Logics/Propositional/CookReckhowProperties.lean#L65-L68).
- S. A. Cook and R. A. Reckhow, [“The Relative Efficiency of Propositional Proof Systems”](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf), *Journal of Symbolic Logic* 44 (1979), 36–50, §1, Definition 1.3, p. 37, and the specialization to TAUT, p. 38. The encoding parameter belongs to the stated specialization.
