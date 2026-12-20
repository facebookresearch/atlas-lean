# Renaming variables in binary non-erasing patterns

Over a fixed binary terminal alphabet, renaming the variables of a pattern does not change its non-erasing language. Here renaming means consistently giving distinct variables distinct new variable names and leaving the terminal letters fixed.

In Saarela's binary inclusion problem the two input patterns have variable alphabets $\Xi_1,\Xi_2$ of positive sizes $m,n$. One may rename the variables in one of the two patterns so that one variable alphabet is a subset of the other. Their union then has size $\max\{m,n\}$.

## Depends on

- [Pattern](pattern.md)
- [Non-erasing pattern language](non-erasing-language.md)

## Proof depends on

This renaming step has no separate proof prerequisites.

## Sources

- Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §2 (disjoint variable and terminal alphabets) and §3, proof of Theorem 11 (renaming variables in one input pattern and the size of the union).
