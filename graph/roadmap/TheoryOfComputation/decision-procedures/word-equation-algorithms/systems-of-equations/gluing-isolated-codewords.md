# Gluing isolated codewords in a binary list

This is the shortening step in the binary-code proof. Take two noncommuting words $r,s$ and a list over $\{r,s\}$ containing both entries but no cyclic factor $[r,r]$. Choose a cyclic representative ending in $s$. Glue each $r$ to the $s$ immediately following it, and leave each remaining $s$ alone. The new list is over $\{rs,s\}$. Its concatenation is unchanged, and it is primitive if and only if the chosen list is primitive. The number of entries $rs$ in the new list equals the number of entries $r$ in the old one.

## Depends on

- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

None.

## Sources

- Štěpán Holub, Martin Raška and Štěpán Starosta, [“Binary Codes that do not Preserve Primitivity”](https://doi.org/10.1007/s10817-023-09674-2), *Journal of Automated Reasoning* 67, article 25 (2023), §7.3, gluing construction and its application in the proof of Theorem 25.
