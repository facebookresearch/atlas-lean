# Eliminating terminals with regular and length constraints

Let $p$ be a pattern over a finite nonempty alphabet $\Sigma$ with regular constraints $r$ and a length constraint
$\ell$. For each letter $a$ occurring in $p$, choose a distinct fresh variable $x_a$. Form the terminal-free pattern
$q$ by replacing every occurrence of $a$ by $x_a$ for each such letter. Extend $r$ to $s$ by setting $s(x_a)=\{a\}$,
the singleton language containing the one-letter word $a$. Keep $\ell$ unchanged.

Both the erasing and the non-erasing languages are preserved:

$$
L_M(p,r,\ell)=L_M(q,s,\ell) \qquad (M \in \{E,NE\}).
$$

## Depends on

- [Pattern languages with length constraints](pattern-languages-with-length-constraints.md)

## Proof depends on

- [Single-word languages are regular](../../../automata-and-formal-languages/regular-languages-and-finite-automata/finite-languages/singleton-word.md)

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with length constraints is undecidable", CPM 2025, LIPIcs 331, paper 4, doi:10.4230/LIPIcs.CPM.2025.4, arXiv:2411.06904v2, §4, Corollary 16 and the construction immediately before it.
