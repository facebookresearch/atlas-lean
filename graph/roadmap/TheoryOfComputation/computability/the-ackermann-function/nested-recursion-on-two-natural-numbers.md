# Nested recursion on two natural numbers

The Ackermann function $A$ takes two natural numbers and is defined by $A(0,n)=n+1$, $A(m+1,0)=A(m,1)$ and $A(m+1,n+1)=A(m,A(m+1,n))$.

Source: Mathlib, [`ack`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Ackermann.lean#L66 "ack").
