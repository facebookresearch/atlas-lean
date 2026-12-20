# Cantor normal form to an ordinal base

For ordinals $b,o$, the base-$b$ expansion of zero is the empty sequence. For $o>0$ and $b>1$, take the greatest exponent $e$ with $b^e\le o$, record the pair $(e,o/b^e)$, and continue with the remainder $o\bmod b^e$. For $b=0$ or $1$, a nonzero $o$ instead has the single pair $(0,o)$.

## Idea

Each step records a leading power and its coefficient before expanding what remains. In base $\omega$ this gives the familiar descending powers of $\omega$.

## Statements

- [The recursive base expansion of an ordinal (`Ordinal.CNF`)](the-recursive-base-expansion-of-an-ordinal.md).

## Background

- [Division with remainder for ordinals](../division-with-remainder-for-ordinals/README.md).
