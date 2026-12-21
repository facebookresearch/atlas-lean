# Ordered procedure declarations

For a finite list of natural arities, a library stores
one Boolean straight-line body per entry. A body of arity $r$ uses $r$ formal input wires and
returns one bit. It can use binary NAND ($\neg(a\land b)$) or call earlier bodies, but cannot
call itself or a later declaration. Within a body, gates may read only inputs and earlier gates.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The representation of ordered single-result declarations is defined here.
