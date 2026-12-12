# Jumbled equations have nearby Lex Normal Forms

Let $E$ be a jumbled basic regular word equation. There is an equation $E'$ in Lex Normal Form and natural numbers $n_1,n_2\in O(|E|^4)$ such that

$$
E\Rightarrow^{n_1}E'
\quad\text{and}\quad
E'\Rightarrow^{n_2}E.
$$

Thus both directed distances between $E$ and $E'$ in their length-preserving Nielsen component are $O(|E|^4)$, with constants independent of $E$.

## Depends on

- [Jumbled basic regular equations](jumbled-basic-regular-equations.md)
- [Lex Normal Form for basic regular equations](lex-normal-form-of-basic-regular-equations.md)
- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)

## Proof depends on

- [The Nielsen invariant is preserved by length-preserving transformations](nielsen-invariant-is-preserved.md)

## Expansion

The proof of Theorem 7.11 needs Definition 7.1, Lemma 7.2 and Corollary 7.3 to turn the shortcut relation into bounded Nielsen paths; Definition 7.4, Theorem 7.5 and Lemma 7.6 to reach normal form; Definitions 7.7–7.10 and Fact 7.9 for blocks, block decompositions and Lex Normal Form; and Lemmas 7.12–7.17 for the block-by-block normalization. Lemma 7.17 is the induction step used to make each internal block lex-minimal. These ingredients need pages before this result is ready to prove.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Theorem 7.11.
