# A stage budget scales with word width

Suppose a circuit with three Boolean inputs and two
outputs uses at most $c$ binary NAND gates and returns bits $u,v$ satisfying $2u+v=a+b+d$ on
all inputs $a,b,d$. For every width $n=k+1$ there is a pure NAND circuit with at most $cn$ gates
that adds two unsigned words. The inputs are consecutive blocks of $n$ bits; the $n+1$ outputs
give the exact sum. Each block and the output use the highest place first. No constant gate or
extra input pin supplies a starting carry.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The width-linear gate bound from an arbitrary stage satisfying the stated specification is proved here.
