# Derivation and length of an intermediate certificate

Let $g$ have arbitrary terminals
and nonterminals with decidable equality; neither type need be finite. Each rule has two
nonterminal children, one terminal, or empty output at the start only, and an empty rule
requires the start to be absent from all outputs. Use any list of rules drawn from $g$. If
round $k$ returns $w$ for nonterminal $A$, then $A$ yields the terminal word $w$ in $g$ and
$2|w|\le 2^k$.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Derivability and the length bound at each round of this particular algorithm are proved here.
