# Nonperiodic morphisms preserve primitive binary words with at least two occurrences of each letter

Let $a,b$ be distinct letters, let $W\in\{a,b\}^*$ be primitive, and suppose that $a$ occurs at least twice in $W$ and $b$ occurs at least twice in $W$. Let $h:\{a,b\}^*\to\Sigma^*$ be a monoid morphism into the words over an alphabet $\Sigma$. If $h(ab)\ne h(ba)$, then $h(W)$ is primitive.

## Depends on

- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [Content of a word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/witt-word-content.md)

## Proof depends on

- [An imprimitive concatenation with the longer codeword occurring twice](longer-codeword-occurs-twice.md)

## Proof

Use the list of codewords, not just their concatenation. Its two possible entries are $h(a)$ and $h(b)$, which do not commute. Call the longer one $x$ and the other $y$, allowing either order in a tie. The list is the primitive word $W$ with its two letters renamed. If its concatenation were imprimitive, the longer-codeword theorem would make the list a cyclic rotation of $[x,x,y]$. Such a list contains $y$ only once, whereas each entry occurs at least twice in $W$.

## Sources

- Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §2, pp. 140:4–5: definition of nonperiodicity and Theorem 7. The paragraph before the theorem gives its historical attribution and the Lyndon–Schützenberger special case.
- Štěpán Holub, Martin Raška and Štěpán Starosta, [“Binary Codes that do not Preserve Primitivity”](https://doi.org/10.1007/s10817-023-09674-2), *Journal of Automated Reasoning* 67, article 25 (2023), §3, list and morphism descriptions and proof overview of Theorem 7; §7, Theorem 25.
- Aleksi Saarela, [“Studying Word Equations by a Method of Weighted Frequencies”](https://doi.org/10.3233/FI-2018-1722), *Fundamenta Informaticae* 162 (2018), 223–235, Theorem 5.3, for a different proof using the equation $W=Z^m$.
