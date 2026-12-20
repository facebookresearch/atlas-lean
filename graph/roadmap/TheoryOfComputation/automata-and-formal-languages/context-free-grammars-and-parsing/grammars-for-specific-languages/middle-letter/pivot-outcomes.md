# Outcomes of all possible pivot positions

Select a particular one, with prefix $l$ and suffix $r$. After pushing the prefix and consuming
the pivot, the machine pops $\min(|l|,|r|)$ marks. If the suffix is at least as long as the
prefix, the next step empties the stack, leaving precisely the suffix after its first $|l|$
letters. Otherwise the machine reaches a stationary post-guess self-loop at the endmarker.
Rejecting early halts and infinite branches are therefore not conflated.

## Sources

- Maheshwari–Smid, 29 August 2024, §3.6.3, transition cases, p. 119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Residual input, stack height and branch clocks are consequences of the specific transition table.
