# Tilted finite distribution

For any Boolean function $f$ on $n$ bits, chosen bit $b$
and $0<δ≤1 / 2$, assign raw weight $1 - δ$ to each word with output $b$ and $δ$ to each other
word. Divide all weights by their sum. Every word has strictly positive probability, including
when one fiber is empty.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.4, Problem 6.6(2) and hint, pp. 205–206: the exercise asks for an adversarial source and suggests weighting output fibers. Here weights 1−δ and δ are assigned per input word before normalizing, not as fixed total masses per fiber; empty fibers cause no division.
