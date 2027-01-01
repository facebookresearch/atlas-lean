# Sets closed under joins and meets

Let $L$ be a join semilattice and $S$ a subset of $L$. The subset is join-closed if for every $a,b\in S$ their binary join, the least upper bound of $a$ and $b$, also belongs to $S$. This condition is vacuous for the empty subset.

## Idea

Binary closure asks for no nullary operation, so it does not require a bottom element. Reversing the order turns the same test into meet-closure: the greatest lower bound of each pair of members must again belong to the subset.

## Statements

- [Subsets closed under binary joins (`SupClosed`)](subsets-closed-under-binary-joins.md).
- [Closure under countable nonempty suprema (`CountableSupClosed`)](closure-under-countable-nonempty-suprema.md). This extends the binary closure question to existing least upper bounds of nonempty countable subsets.
- [Inf-closure of a subset (`infClosure`)](inf-closure-of-a-subset.md). The meets of the finite nonempty subsets of a subset form the least subset closed under binary meets that contains it.
