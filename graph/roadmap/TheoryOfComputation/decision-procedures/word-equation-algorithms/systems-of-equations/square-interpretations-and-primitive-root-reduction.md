# Square interpretations and reduction to primitive codewords

This node covers the two stages of the cyclic-square argument for binary codes. First consider noncommuting primitive words $x,y$ with $|y|\le |x|$. In the core case, a primitive list has imprimitive concatenation and has $[x,x]$ as a cyclic factor. Section 7.1 studies how the square $xx$ can be read across codeword boundaries. Second, §7.2 removes the assumption that the codewords are primitive. It replaces each entry by a list of copies of its primitive root, without changing the concatenated word.

## Expansion

Separate the analysis of a square read across boundaries (§§4–6 and §7.1) from the passage to lists of primitive roots (§7.2). In the latter step the lengths of the primitive roots need not have the same order as the lengths of the original words. The proof of Lemma 30 considers both cyclic squares precisely so it can use the core case in either order.

## Depends on

- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

- [Unique primitive root of a word](unique-primitive-root.md)
- [Periodicity lemma of Fine and Wilf](fine-and-wilf-periodicity-lemma.md)
- [Commuting words are powers of a common word](../../word-equations-with-length/commuting-words-are-powers-of-a-common-word.md)

## Sources

- Štěpán Holub, Martin Raška and Štěpán Starosta, [“Binary Codes that do not Preserve Primitivity”](https://doi.org/10.1007/s10817-023-09674-2), *Journal of Automated Reasoning* 67, article 25 (2023), §§4–6 (interpretations, including Theorem 21), §7.1 (Lemma 26) and §7.2 (primitive-root replacement, through Lemma 30).
