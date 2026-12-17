# Weight of split triples via their pairs across a binary cut

The input
pair table assigns to two distinct vertices the total triple weight containing both.
A split triple has two pairs crossing the cut, with exactly one endpoint on the selected
side in each. Subtract internal neighbors before dividing by two. The pair table is
symmetric and may be summed over all third vertices, with repeated vertices given zero weight.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, graph cuts, pp. 31–32. Vadhan considers the value of graph cuts. This observation for weighted triples is defined here.
