# A gate bound for multioutput NAND circuits

Every Boolean function on $n>0$ input bits
with $m>0$ output bits is computed by a single
circuit with at most $4m2^n$ binary NAND gates. The circuit has no primitive constant gates;
fan-out and the designation of output wires do not count as gates.

## Sources

- B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §6.1, p. 102, paragraph following Definition 6.1, <https://theory.cs.princeton.edu/complexity/book.pdf>. The authors state universality of AND, OR and NOT for Boolean maps. The multioutput bound $4m2^n$ for constant-free NAND gates on nonempty input tuples is proved here.
