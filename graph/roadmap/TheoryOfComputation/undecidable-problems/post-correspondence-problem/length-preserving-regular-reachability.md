# Regular-to-regular reachability in length-preserving semi-Thue systems is Σ⁰₁-complete

An instance consists of a finite alphabet $A$, a finite set $\Delta$ of string rewriting rules $l\to r$ over $A$ with $|l|=|r|$ for every rule, and two regular languages $P_1,P_2\subseteq A^*$ given by finite automata. A step replaces one occurrence of $l$ by $r$, leaving the words on its left and right unchanged.

The problem asks whether some $x\in P_1$ rewrites to some $y\in P_2$ in zero or more steps. Its yes-instances are $\Sigma^0_1$-complete under computable many-one reductions. The inputs at the two ends are **languages**, not individual words.

## Depends on

- [One-step rewriting](../string-rewriting-systems/step.md)
- [Derivations in a string rewriting system](../string-rewriting-systems/derives.md)
- [Regular languages and finite automata](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Encoding Turing machines with length-preserving rewriting](length-preserving-machine-encoding.md)

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §7, p. 11, proof of Theorem 20: definition of a semi-Thue system and the paragraph beginning “The Reachability Problem for semi-Thue systems”.
