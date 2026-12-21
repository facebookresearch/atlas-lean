# Changing a program changes a data slice by at most a complement

Fix any output of a
Boolean circuit with binary XOR (inequality of bits) and nullary $0,1$ gates. Its input has a
block of $k$ program bits followed by $n$ data bits. For any two fixed program words $p,q$,
there is a bit $b$ such that, at every data word $x$, the output on $(p,x)$ is the output on
$(q,x)$ XOR $b$. The program words do not vary with $x$; neither needs to encode a valid program.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The pointwise complement-or-agreement relation between two program slices is proved here.
