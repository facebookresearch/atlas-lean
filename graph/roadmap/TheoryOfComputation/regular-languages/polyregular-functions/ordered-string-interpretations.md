# String-to-string interpretations with ordered word models

The ordered model of a word $w$ over a finite alphabet $\Sigma$ has the positions of $w$ as its universe, their natural order $\leq$, and a unary predicate $P_a$ for each $a\in\Sigma$, true at precisely the positions labelled $a$.

For finite alphabets $\Sigma$ and $\Gamma$, a function $f:\Sigma^*\to\Gamma^*$ is an **order-MSO string-to-string interpretation** if there are a dimension $k\geq 1$ and an MSO interpretation which, on the ordered model of every $w$ of length at least two, gives a structure isomorphic to the ordered model of $f(w)$. A universe formula selects the output positions from the input $k$-tuples; a formula on two selected tuples defines their order, and one formula on a selected tuple for each $b\in\Gamma$ defines its label. The first-order version requires first-order formulas throughout.

The length restriction is on the interpretation, not on the domain of $f$: it puts no condition on $f$ at the empty word or at a one-letter word. For an input with at most one position, there is at most one $k$-tuple, whatever the positive dimension; such tuples alone cannot represent additional copies.

For example, the concatenation of all reversed prefixes of a word over $\{a,b\}$ has a first-order interpretation of dimension two. The universe consists of pairs $(i,j)$ with $j\leq i$, and the letter of $(i,j)$ is the letter at $j$. Its output order is

$$
(i,j)\leq_{\mathrm{out}}(i',j')\quad\Longleftrightarrow\quad i<i'\ \lor\ (i=i'\ \land\ j\geq j').
$$

Thus the successive prefixes of $abbb$ contribute $a$, $ba$, $bba$ and $bbba$.

## Depends on

- [Fixed-dimensional MSO interpretations of relational structures](fixed-dimensional-mso-interpretations.md)
- [Monadic second-order logic over words](../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.2, Definition 2, footnote 1 and Example 3, pp. 106:4–106:5.
