# A binary description of NAND wiring

For a circuit on $n$ Boolean inputs with $s$
ordered two-argument NAND gates and $m$ designated output wires, number the inputs from zero
and the gates from $n$. Record the first operand of every gate in order, then all second
operands, then the output wires in order. Each of the $2s+m$ addresses occupies
$1+\lfloor\log_2(n+s)\rfloor$ bits, least significant first (one bit if $n+s=0$).
Input names and destination names are not stored; repeated operands and outputs are allowed.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The binary wiring descriptor and its address order are defined here.
