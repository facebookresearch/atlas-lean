# The quotient term algebra satisfies every equation of its theory

Fix a ranked signature $\Sigma$, a countably infinite variable set $X$, and **any** set $E$ of universally closed equations between finite terms in $T_\Sigma(X)$. Form $Q$ from the equivalence classes for $s\sim t$ iff $E\vdash s\approx t$ in the equational calculus. The carrier is nonempty because variables are terms. Interpret a symbol $f$ of arity $n$, including $n=0$, by sending $([t_1],\ldots,[t_n])$ to $[f(t_1,\ldots,t_n)]$.

Then $Q\models E$: for every $s\approx t$ of $E$ and every assignment $\gamma:X\to Q$, evaluation of $s$ and $t$ in $Q$ at $\gamma$ gives the same class. This is satisfaction in **one** specified algebra, not the completeness assertion that truth in all $E$-algebras implies derivability.

## Proof sketch

Reflexivity, symmetry and transitivity make the quotient relation an equivalence. Congruence makes each interpretation independent of the representatives of its arguments (Lemma 4.3). For the finitely many variables occurring in the equation, choose terms $v_i$ representing their assigned classes and make the simultaneous substitution $\sigma(x_i)=v_i$, the identity on the remaining variables. For every term $u$ in these variables, induction on its finite tree gives that its value at $\gamma$ is $[u\sigma]$: the variable case is the choice of representatives and the function case uses the quotient operation. The Instance rule gives $E\vdash s\sigma\approx t\sigma$, so these two values coincide. Only finitely many representatives are needed even when $E$ is infinite.

## Depends on

- [The Instance and Congruence rules of the equational calculus](equational-calculus.md)
- [Satisfaction of a set of universally closed equations](equational-consequence-and-e-algebras.md)
- [Evaluation under an assignment](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Proof depends on

- [Induction on the size of a finite term, for the evaluation formula](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.2, p. 107 (universally closed equations and the equational calculus), p. 108 (the quotient, Lemma 4.3 on well-defined operations and Lemma 4.4 on satisfaction). The target of this page is Lemma 4.4.
