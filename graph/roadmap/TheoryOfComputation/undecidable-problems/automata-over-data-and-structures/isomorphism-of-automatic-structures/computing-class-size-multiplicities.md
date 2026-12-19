# Computing the number of classes of a given size

There is an algorithm that takes an automatic presentation of an equivalence structure $\mathcal E=(D;E)$ and a class size $n\in\mathbb N\cup\{\aleph_0\}$ and returns $h_{\mathcal E}(n)$, the number of its classes of that size. Both the input size and the answer may be countably infinite.

## Proof sketch

Kuske, Liu and Lohrey count one word per class: its least member in length-lexicographic order (first by length, then lexicographically). In the automatic expansion by this order, first-order logic with the quantifier “there exist infinitely many” can express, for each proposed $m$, that there are exactly $m$ such representatives whose class has size $n$. The authors test $m=\aleph_0,0,1,2,\ldots$ until the sentence holds. Testing the infinite case is what lets the algorithm return an answer even when there are infinitely many classes of size $n$.

## Depends on

- [Automatic structures and presentations](automatic-structure.md)
- [The class-size profile of a countable equivalence structure](equivalence-class-size-profile.md)

## Proof depends on

- [Uniform decidability for automatic presentations with the infinity quantifier](automatic-structure.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), §§2–3, the computation of $h_{\mathcal E}$ at the start of §3. See also [arXiv:1001.2086v1](https://arxiv.org/abs/1001.2086v1), Theorem 1 and the opening of §3.
