# Subalphabet projections are definable in the basic subword logic

Let $A$ be a finite alphabet and $B\subseteq A$. For $x\in A^*$, let $\pi_B(x)$ be the word obtained by keeping just the letters in $B$, in their original order. In the basic logic over $A^*$, the condition $x\in B^*$ has a quantifier-free definition using just $x$. Each of the following relations has a $\Pi_1\cap\mathrm{FO}^3$ definition with free variables $x,y$:

- $\pi_B(y)\sqsubseteq x$;
- $x=\pi_B(y)$;
- $\pi_B(x)=\pi_B(y)$.

Here $\Pi_1$ is the universal fragment. The formulas are computable from $A$ and $B$; the bounds on variable names include the free variables.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

None.

## Sources

- P. Karandikar and P. Schnoebelen, “Decidability in the logic of subsequences and supersequences”, FSTTCS 2015, LIPIcs 45, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; arXiv:1510.03994v1, Section 3.1, P1–P4, p. 4 (read 23 December 2026).
