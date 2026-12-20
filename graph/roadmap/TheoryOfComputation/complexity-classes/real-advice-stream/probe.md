# Reading an indexed advice slot by exact comparisons

Starting with a register value $x$, shift left one base-eight digit for every slot through
index $i$. The symbols zero, three and six encode absence and the two possible bit values.
The returned pair consists of the requested symbol and the number of field multiplications,
subtractions and strict comparisons performed. The thresholds are two and five after scaling.

## Sources

- Arora and Barak, 8 January 2007 draft, Remark 14.20, p. 263, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes recovering binary advice from a hardwired real. This reader and its operation count are defined here.
