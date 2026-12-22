# A Turing step has radius one

At every $i\in\mathbb Z$, the encoded successor is
obtained from the three old letters at $i-1,i,i+1$ by the same rule. The input row encodes
an actual configuration, so it has exactly one head. There is no boundary at zero, and the
successor of a halted configuration is that configuration itself.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Pointwise step agreement on the two-sided tape with absorbing halted configurations is proved here.
