# Enumerator of tuples of positions

A $k$-enumerator lists tuples of positions of an input word; it is definable when two first-order formulas give the list and its order, and programmable when a first-order for-program outputs it.

Let $k \in \mathbb{N}$. A *$k$-enumerator* over an alphabet $\Sigma$ is a function that takes a string $w \in \Sigma^*$ and returns a list of $k$-tuples of positions of $w$ in which every tuple appears at most once (but positions may appear in several tuples).

- A $k$-enumerator is *definable* if there are two first-order formulas over the [ordered model](string-to-string-mso-interpretation.md) of the input: one with $k$ free variables, saying when a tuple is part of the output list, and one with $2k$ free variables, defining a total order on the tuples selected by the first formula. The order of the output list is the one given by the second formula.
- A $k$-enumerator is *programmable* if its output is computed by a first-order definable [for-program](for-program.md) that, instead of outputting letters, uses instructions `output (x1,...,xk)` with position variables `x1, ..., xk`. The order of the output list is then the order in which the output instructions are executed.

## Remarks

In Section 4, Example 10, Bojańczyk, Kiefer and Lhote enumerate the positions of the reversed prefixes from Example 3. For each successive prefix endpoint $i$, list $(i,j)$ with $j$ descending from $i$ to $1$. The comparison in Example 3 needs no quantifiers, although the general definition allows them.

## Depends on

- [For-program](for-program.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, the paragraph "Enumerators" (including footnote 3) and Example 10.
