# Exact variance and relative-error tail of the online block

Use finite key and seed alphabets with measurable singleton seeds on a probability space. Each
cell chooses a measurable seed; the cells are pairwise independent and each hash supplies
unbiased, four-wise independent signs. For positive $t$ and tolerance $ε>0$, the block is
unbiased. Its variance is the exact single-sketch variance divided by $t$, even with only
pairwise-independent cell seeds. The probability of strict relative error beyond $ε$ is at most
$2/(tε^2)$. The closed accuracy interval includes its endpoints and is the singleton zero when
the net vector vanishes.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(1)–(3), p. 76; the questions ask about a sign square and one-percent accuracy. Here the merged AMS moment identities are applied to signed frequencies and then to the actual counter mean.
