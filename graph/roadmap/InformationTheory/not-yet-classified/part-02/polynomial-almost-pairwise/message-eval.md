# Evaluation in terms of the input bits

For any $n$-bit input $x$ and labeling of the
field by $m+w$ bits, evaluate the polynomial of $k$ blocks at $a$. Coefficient $i$ is the
field label of the consecutive bits starting at offset $i(m+w)$, with entries at and beyond
$n$ set to false. Each coefficient is multiplied by $a^i$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1), pp. 74–75; the hint evaluates ∑xᵢaⁱ for field inputs; here that formula is proved for labeled consecutive bit blocks, including a padded last block.
