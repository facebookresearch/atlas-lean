# PSPACE-hardness for a path of identity transducers

Satisfiability is PSPACE-hard even for constraints of the following form. The input consists of $m\geq 1$ finite automata $A_1,\ldots,A_m$ over a common finite alphabet $\Sigma$. There is one word variable $x_i$ with membership $x_i\in L(A_i)$ for each $i$, and the only binary tests are $\mathrm{Id}(x_i,x_{i+1})$ for $1\leq i<m$, where $\mathrm{Id}=\{(w,w):w\in\Sigma^*\}$ is fixed. The reduction in Theorem 6.7 uses the pairs $(i,i+1)$: the path instance has a solution if and only if the automata accept a common word.

## Depends on

- [Forest conjunctions of binary transducer atoms](forest-conjunctions-of-binary-transducer-atoms.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [The common-word lower bound for finite automata](finite-automata-common-word-lower-bound.md)

## Sources

- P. Barceló, D. Figueira and L. Libkin, [“Graph logics with rational relations”](https://doi.org/10.2168/LMCS-9(3:1)2013), *Logical Methods in Computer Science* 9(3:1), 2013, [full text](https://arxiv.org/abs/1304.4150v2), §6.2, proof of Theorem 6.7, first paragraph (the fixed relation $S_0$ and the path $I$).
