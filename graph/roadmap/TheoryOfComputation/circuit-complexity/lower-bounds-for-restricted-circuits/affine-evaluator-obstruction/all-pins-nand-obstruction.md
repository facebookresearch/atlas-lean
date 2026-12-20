# The obstruction persists when every data pin must be read

Take $n=2+t$ Boolean inputs
and allow $s≥t+1$ binary NAND gates per one-output program. Assign each permitted circuit a
fixed $k$-bit code independent of the data. For any one-output Boolean evaluator using only
binary exclusive-or and constant $0,1$ gates, there is a permitted program in which each input
occurs as a gate operand. With that program's code fixed before the raw data bits, the evaluator
errs on at least $2^t$ data words. The witness uses $t$ irrelevant gates to read the extra pins,
then designates its last gate, the NAND of the first two inputs.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The obstruction with no unused data pins is proved here.
