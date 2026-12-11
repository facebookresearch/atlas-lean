# From a generalized correspondence decider to semi-Thue accessibility

Fix a positive integer $k$. If the [generalized Post correspondence problem](generalized-post-correspondence-on-words.md) is decidable on alphabets with exactly $k+2$ letters, then $\mathrm{Access}(k)$ is decidable. In $\mathrm{Access}(k)$ the input consists of a finite alphabet, a semi-Thue system on that alphabet with exactly $k$ rules, and two words $u,v$; the question is whether $u$ rewrites to $v$ in zero or more steps.

## Depends on

- [The generalized Post correspondence problem on words](generalized-post-correspondence-on-words.md)
- [The reachability problem for string rewriting](../../../../undecidable-problems/string-rewriting-systems/sr.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Separate the encoding of a rewriting instance by two morphisms from the equivalence between reachability and the resulting generalized correspondence equation (Nicolas, §3, proof of Theorem 1).

## Sources

- J. Cassaigne and F. Nicolas, [“On the decidability of semigroup freeness”](https://doi.org/10.1051/ita/2012010), *RAIRO – Theoretical Informatics and Applications* 46 (2012), [§7.1, Definition 7.2 and fact (1) below Theorem 7.8, pp. 388–389](https://www.numdam.org/item/10.1051/ita/2012010.pdf).
- F. Nicolas, [“(Generalized) Post Correspondence Problem and semi-Thue systems”](https://arxiv.org/abs/0802.0726), §3, Theorem 1 and its proof (construction).
