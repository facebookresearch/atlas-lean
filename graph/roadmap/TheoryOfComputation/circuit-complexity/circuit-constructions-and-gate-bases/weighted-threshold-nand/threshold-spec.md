# A quadratic gate bound for signed weighted thresholds

Let $n>1$ and fix integer weights $a_i$ and an integer bias $b$, each in the inclusive interval
$[-2^n,2^n]$. For every Boolean input $x$, the output is one exactly when
$\sum_{i=0}^{n-1}a_i x_i>b$, reading false and true as $0$ and $1$. Equality returns zero.
The circuit has at most $61n^2$ binary NAND gates, including the gates producing its constant
signals. Input positions and wires do not count. Parameters are fixed when the circuit is built.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Correctness and the quadratic NAND budget under the displayed bounds on the weights and bias are proved here.
