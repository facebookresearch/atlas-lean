# Output-layer pruning preserves the computation

Given a circuit with one output, the
trimmed circuit uses at most as many gates. Its output keeps its original depth, and the
maximum over *all* remaining gate depths equals that depth. Both circuits evaluate identically
on every input for any interpretation of their common signature.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Preservation of the computed function and output depth under pruning, with the stated size and depth bounds, is proved here.
