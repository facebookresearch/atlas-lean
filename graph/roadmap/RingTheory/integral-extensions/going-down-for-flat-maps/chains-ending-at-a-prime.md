# Lifting a finite prime chain with its top prime prescribed

Let $f:R\to S$ be a unital map of commutative rings satisfying going down. Start with a finite strictly increasing chain $p_0\subsetneq\cdots\subsetneq p_n$ of primes of $R$ and a chosen prime $Q$ of $S$ with $f^{-1}(Q)=p_n$. There is a strictly increasing chain $Q_0\subsetneq\cdots\subsetneq Q_n$ in $\operatorname{Spec}(S)$ with $Q_n=Q$ and $f^{-1}(Q_i)=p_i$ at every index. The two chains have the same length $n$, including the one-point case $n=0$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §23, p. 105, opening chain formulation via Corollary 7.12 (p. 33); after Proposition 11.20, p. 49, the chain result is also noted for flat maps. The pinned theorem takes only the going-down property and prescribes the top prime.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.exists_ltSeries_of_hasGoingDown](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L70 "Ideal.exists_ltSeries_of_hasGoingDown").
