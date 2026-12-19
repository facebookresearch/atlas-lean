# Online signed counter vector

For each update $(a,v)$ and each cell $j$, evaluate the hash of $a$ at its retained seed
and add $v$ times its sign. This left fold starts from any supplied state, not from a
histogram or a buffered list of previous updates.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76; the exercise describes unit arrivals. Here the same counter bank processes integer increments.
