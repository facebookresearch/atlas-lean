# The range avoidance problem Avoid and its restriction C-Avoid to a circuit class

**Avoid**: given a Boolean circuit $C\colon\{0,1\}^n\to\{0,1\}^m$ with $m>n$ (the *stretch*), output some $y\in\{0,1\}^m$ such that $C(x)\neq y$ for every $x\in\{0,1\}^n$.

For a class $\mathcal{C}$ of multi-output circuits, **$\mathcal{C}$-Avoid** restricts the input to circuits in which every output bit is computed by a $\mathcal{C}$ circuit. In particular, for a constant $k$, **$\mathrm{NC}^0_k$-Avoid** restricts to circuits in which each output bit depends on at most $k$ input bits.

## Remarks

Every instance has a solution because $|\mathrm{Im}(C)|\le 2^n<2^m$; the sources identify $m=n+1$ as the hardest case.

## Sources

- Robert Kleinberg, Oliver Korten, Daniel Mitropolsky and Christos Papadimitriou, "Total Functions in the Polynomial Hierarchy", ITCS (2021), LIPIcs 185, Section 2 (the problem Empty, and the remark that a larger codomain reduces to it).
- Oliver Korten, "The Hardest Explicit Construction", FOCS (2021), arXiv:2106.00875, Definition 3 (Empty).
- Hanlin Ren, Rahul Santhanam and Zhikun Wang, "On the Range Avoidance Problem for Circuits", FOCS (2022), ECCC TR22-048, Problem 1.1 (Avoid), Section 1.1 and Question 1.3 ($\mathcal{C}$-Avoid), Section 1.3.3 (the stretch).
