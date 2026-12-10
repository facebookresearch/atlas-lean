# Cook–Reckhow proof systems for a language

Fix finite alphabets $\Gamma$ and $\Delta$, bit encodings for their symbols, and a language $L\subseteq\Delta^*$. A proof system for $L$ consists of a total function $P:\Gamma^*\to\Delta^*$ computable in polynomial time in the induced bit encoding of the input word, with $\operatorname{range}(P)=L$. A word $x$ is a proof of $y$ exactly when $P(x)=y$. The domain includes the empty word.

## Sources

- [`Cslib.Complexity.CookReckhowSystem`](https://github.com/facebookresearch/atlas-lean/blob/f93c474d27bdd7e69a0ac8634d4f209b85928d84/CSLibExt/Logics/Propositional/CookReckhow.lean#L41-L48).
- S. A. Cook and R. A. Reckhow, [“The Relative Efficiency of Propositional Proof Systems”](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf), *Journal of Symbolic Logic* 44 (1979), 36–50, §1, Notation 1.2 and Definition 1.3, p. 37 (finite alphabets, polynomial-time functions and surjectivity).
