# A random block target is critical with high probability

Let $n=2^b$, fix a partition of $\{0,1\}^{3b}$ into $n$ blocks of size $n^2$, and include each ground-set point in $A$ independently with probability $1/2$. The probability that $A$ is critical tends to $1$ as $b\to\infty$.

## Proof sketch

Fix a block $i$ and condition on the pieces of $A$ outside it. The missing piece is still uniform among the $2^{n^2}$ subsets of that block. For $s=n\log_2 n$, a construction from the remaining pieces and the coordinate sets using at most $s$ operations has a description of length $O(s(\log s+\log n))$ bits. Thus the probability of constructing $A$ without piece $i$ in at most $s$ steps is $o(1/n)$. The union bound over the $n$ choices of $i$ gives the claim.

## Depends on

- [Critical targets in the block construction](critical-block-targets.md)

## Proof depends on

- [Description length of a block construction](encoding-short-block-constructions.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, Lemma 9 and its proof, p. 22:15.
