# Natural numbers as sums of nonconsecutive Fibonacci terms

Let $F_0=0$, $F_1=1$ and $F_{i+2}=F_{i+1}+F_i$. Natural numbers are in bijection with finite decreasing sequences of indices at least $2$ whose consecutive entries differ by at least $2$. From a positive number repeatedly subtract the largest Fibonacci term not exceeding the remainder, recording its index among the terms starting at $F_2$; zero gives the empty sequence. The inverse sends the sequence to the sum of its Fibonacci terms.

Source: Mathlib, [Zeckendorf, line 175](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Fib/Zeckendorf.lean#L175 "Nat.zeckendorfEquiv").
