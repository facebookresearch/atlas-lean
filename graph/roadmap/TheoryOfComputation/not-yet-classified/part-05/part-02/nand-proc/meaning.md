# Evaluation by calls

For a finite acyclic library of single-output procedures, interpret
each operation on a tuple of bits of its declared arity. Binary NAND returns $\neg(a\land b)$;
a call evaluates its stored straight-line body on the actual bits, using only earlier meanings,
and reads its one return wire. No compiled circuit enters this definition.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The recursive interpretation of procedure calls is defined here.
