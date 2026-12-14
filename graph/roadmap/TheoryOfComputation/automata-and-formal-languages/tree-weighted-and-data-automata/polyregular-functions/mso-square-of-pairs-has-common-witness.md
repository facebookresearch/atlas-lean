# An MSO-definable square of pairs has one witness for linearly many pairs

Fix a finite alphabet and a [monadic second-order formula over words](../../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md) $\varphi(x,y,z)$ with three free position variables. There is a constant $\lambda>0$, depending only on the formula, with the following property. Let $n\ge 1$ be an integer, and let $X$ and $Y$ each be a set of $n$ positions in the same input word. If for every $(x,y)\in X\times Y$ there is a position $z$ satisfying $\varphi(x,y,z)$, then a single position $z$ satisfies $\varphi(x,y,z)$ for at least $\lambda n$ pairs in $X\times Y$.

For the proof, group witnesses by the information about their position relative to $X\cup Y$ and the bounded MSO information needed from the adjoining word segments. For a fixed input word and formula there are only linearly many such types in $n$; witnesses of the same type can be exchanged for pairs from the square. With $n^2$ pairs, some type therefore supplies a common witness for linearly many pairs.

## Depends on

- [Monadic second-order logic over words](../../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

- [Büchi–Elgot–Trakhtenbrot theorem](../../../omega-automata-and-games/monadic-logic-on-infinite-words/mso-definable-languages-are-regular.md)

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 3.1.2, Claim 3.8 and its proof.
