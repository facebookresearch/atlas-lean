# Exhaustive seed evaluation with a charge

For each occurrence in an ordered seed
list, evaluate the generator and then the decision test. Each returns a value and a natural
cost. Sum the two costs on every occurrence, even if two seeds give the same generated coins;
return the number of accepting trials and the total charge.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1.2, proof of Theorem 7.5, p. 217, enumerates every seed; the charged evaluator and variable per-call cost model are defined here.
