# The recursive base expansion of an ordinal

For ordinals $b,o$, the base-$b$ expansion of zero is the empty sequence. For $o>0$ and $b>1$, take the greatest exponent $e$ with $b^e\le o$, record the pair $(e,o/b^e)$, and continue with the remainder $o\bmod b^e$. For $b=0$ or $1$, a nonzero $o$ instead has the single pair $(0,o)$.

## Sources

- Mathlib, [`Ordinal.CNF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/CantorNormalForm.lean#L70 "Ordinal.CNF").
