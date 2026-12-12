# Enumerator of tuples of positions

A $k$-enumerator lists tuples of positions of an input word; it is definable when two first-order formulas give the list and its order, and programmable when a first-order for-program outputs it.

Let $k \in \mathbb{N}$. A *$k$-enumerator* over an alphabet $\Sigma$ is a function that takes a string $w \in \Sigma^*$ and returns a list of $k$-tuples of positions of $w$ in which every tuple appears at most once (but positions may appear in several tuples).

- A $k$-enumerator is *definable* if there are two first-order formulas over the [ordered model](string-to-string-mso-interpretation.md) of the input: one with $k$ free variables, saying when a tuple is part of the output list, and one with $2k$ free variables, defining a total order on the tuples selected by the first formula. The order of the output list is the one given by the second formula.
- A $k$-enumerator is *programmable* if its output is computed by a first-order definable [for-program](for-program.md) that, instead of outputting letters, uses instructions `output (x1,...,xk)` with position variables `x1, ..., xk`. The order of the output list is then the order in which the output instructions are executed.

## Remarks

The source's claims beyond the statement above. Bojańczyk, Kiefer and Lhote (Section 4, Example 10): the $2$-enumerator that outputs all pairs $(x_1, x_2)$ with $x_2 \le x_1$, listed in lexicographic order with $x_1$ in increasing order and $x_2$ in decreasing order, sends $abbb$ to

$$(1,1), (2,2), (2,1), (3,3), (3,2), (3,1), (4,4), (4,3), (4,2), (4,1).$$

It is definable, as witnessed by the order formula $(x_1 < x_1') \lor (x_1 = x_1' \land x_2 \ge x_2')$ of Example 3 of the source, and the following for-program computes the same function:

    for x1 in first..last
      for x2 in last..first
        if x2 ≤ x1 then
          output (x1,x2)

## Depends on

- [For-program](for-program.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, the paragraph "Enumerators" (including footnote 3) and Example 10.
