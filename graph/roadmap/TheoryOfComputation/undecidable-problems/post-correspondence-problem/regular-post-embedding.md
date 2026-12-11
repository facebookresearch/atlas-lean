# The regular Post embedding problem

Let $\Sigma$ and $\Gamma$ be finite alphabets. An instance consists of two word morphisms $u,v:\Sigma^*\to\Gamma^*$, specified by the images of the letters, and a regular language $R\subseteq\Sigma^*$, given by a finite automaton. The morphisms act by concatenation; a letter may have empty image.

The regular Post embedding problem asks whether there is a word $\sigma\in R$ such that $u(\sigma)\sqsubseteq v(\sigma)$. Here $s\sqsubseteq t$ means that $s$ can be obtained by deleting letters of $t$ without changing the order of the others. One may delete all letters or none. The witness ranges over $R$, not just its nonempty words.

## Depends on

- [Regular languages and finite automata](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Scattered occurrences of a word](../words-morphisms-and-patterns/subword-histories/scattered-count.md)

## Proof depends on

None.

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §1 (regular Post embedding), §2 (words and subwords).
