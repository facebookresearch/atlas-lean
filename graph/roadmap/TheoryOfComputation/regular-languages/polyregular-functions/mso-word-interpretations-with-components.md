# String-to-string MSO interpretations with components

In the component convention, an MSO interpretation of $f:\Sigma^*\to\Gamma^*$ acts on ordered word models over the finite alphabets $\Sigma$ and $\Gamma$, including the empty word. It has a finite set $Q$ of components. Component $q$ has a dimension $k_q\in\{0,1,\ldots\}$ and an MSO universe formula $U_q$ with $k_q$ free element variables. On a word with set of positions $A$, the output positions are the disjoint union

$$
\bigsqcup_{q\in Q}\{\bar x\in A^{k_q}: U_q(\bar x)\}.
$$

Thus a position remembers its component as well as its tuple. For each component $q$ and output letter $b\in\Gamma$, an MSO formula defines the $b$-label on the selected tuples of $q$. For each ordered pair of components $(q,r)$, a formula on the concatenated tuples defines the output order between a position of $q$ and a position of $r$. All these formulas are evaluated in the input word; together they must give the ordered model of $f(w)$ on every input $w$.

When there is a component, the dimension is the largest component dimension. A dimension-zero component tests a sentence and selects either the empty tuple or nothing, even on the empty word. A positive-dimensional component has no tuple on the empty word. The component convention is distinct from requiring one positive-dimensional interpretation to realize $f$ only on inputs of length at least two.

## Depends on

- [Monadic second-order logic on relational structures](mso-on-relational-structures.md)
- [Monadic second-order logic over words](../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [*On the Growth Rates of Polyregular Functions*](https://doi.org/10.1109/LICS56636.2023.10175808), LICS 2023, §2.1; [author’s version](https://arxiv.org/abs/2212.11631v3), Definitions 2.1–2.2 and the paragraphs on string-to-string interpretations and their dimension, pp. 2–3.
- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.2, Definition 2 and footnote 1, p. 106:4 (the single positive dimension and the alternative of building in duplication).
