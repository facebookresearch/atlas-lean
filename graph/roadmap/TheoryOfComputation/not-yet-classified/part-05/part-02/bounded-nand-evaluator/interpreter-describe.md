# One interpreter handles every wiring of its shape

Let a circuit on $n>0$ Boolean
inputs have $s$ binary NAND gates in program order and $m$ designated wires. For every input
assignment, supply those bits and then the circuit's binary description to the interpreter
for $(n,s,m)$. Its $m$ results agree in order with evaluation of the given circuit. Each field
has $1+\lfloor\log_2(n+s)\rfloor$ bits. The fields encode first operands, second operands and
outputs as unsigned low-bit-first indices; inputs precede gates. Inputs need not be used and
outputs need not be distinct gates.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Correctness of the interpreter on every descriptor arising from that shape is proved here.
