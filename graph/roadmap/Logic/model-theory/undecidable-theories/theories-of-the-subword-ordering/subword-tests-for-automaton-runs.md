# End letters, adjacent letters and counts in the basic subword logic

Let $A$ be a finite alphabet. For a chosen letter $a\in A$ and a chosen subset $B\subseteq A$, the following unary predicates on $A^*$ have effectively constructible $\Sigma_2\cap\mathrm{FO}^3$ definitions in the basic logic:

- The word is nonempty and its first letter is $a$.
- The word is nonempty and its last letter is $a$.
- No two consecutive positions both contain letters in $B$.
- Exactly two positions contain a letter in $B$.

The last predicate can in fact be defined without quantifiers, with just one variable. The last two conditions count positions, including repeated occurrences of the same letter.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

- [Subalphabet projections are definable in the basic subword logic](subword-projection-definability.md)

## Sources

- P. Karandikar and P. Schnoebelen, “Decidability in the logic of subsequences and supersequences”, FSTTCS 2015, LIPIcs 45, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; arXiv:1510.03994v1, Section 3.1, P5, P7 and P8, pp. 4–5 (read 23 December 2026).
