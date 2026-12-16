# A quarter-error bound over all data words

Give a Boolean circuit with XOR and nullary
$0,1$ gates a fixed $k$-bit program followed by $2+t$ data bits. Compare any designated output
with NAND of the first two data bits, i.e. the negation of their conjunction. At least $2^t$
of the $2^{2+t}$ data words are errors. Thus even after fixing the program, uniformly random
data cannot give success probability greater than $3/4$.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The quarter-error lower bound for each fixed program word is proved here.
