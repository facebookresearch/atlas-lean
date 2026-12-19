# A signed threshold circuit with one Boolean output

For $n>1$ input bits and integer parameters $a_0,\ldots,a_{n-1},b$, use a $2n+2$-bit
two's-complement accumulator. Start at $b$
and subtract $a_i$ when input $i$ is one. Designate the sign bit. The parameters determine
wiring, not runtime inputs. Only binary NAND (negated conjunction) occurs; three gates derive
both constant values from a data pin. Outside the representable signed range the word wraps.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The signed accumulator and pure NAND realization of the fixed-parameter threshold are defined here.
