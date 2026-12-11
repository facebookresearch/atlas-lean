# Alphabet size does not change worst-case separation

Let $n\ge 1$ and $k\ge 2$ be integers. For an alphabet $\Sigma$ of $k$ letters, let $S_k(n)$ be the maximum of $\operatorname{sep}(x,y)$ over distinct $x,y\in\Sigma^n$, where the separating automaton reads letters of $\Sigma$. Then $S_k(n)=S_2(n)$, the worst-case value for binary words of the same length.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)
- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

- [Letterwise preimage is preimage under the letter map](../../syntactic-monoids/inverse-homomorphic-images-of-regular-languages/alphabet-preimage-eq-preimage.md)

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, [“Remarks on Separating Words”](https://doi.org/10.1007/978-3-642-22600-7_12), DCFS 2011, pp. 147–157; [author version](https://arxiv.org/abs/1103.4513v1), §2, Proposition 2 (including the proof by relabeling transitions).
