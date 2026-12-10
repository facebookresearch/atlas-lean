# Q5 Graph Nat

The weights of `q5Graph` as natural numbers, indexed by natural numbers; used to lift a
cut matrix to `ℤ` so that its determinant can be evaluated by the kernel. It uses the
truncated subtraction `10 - e` of `ℕ`. Its cast to `ZMod 5` agrees with `q5Graph` on
natural representatives `i j < 10`; outside that range it need not, for example
`q5GraphNat 0 11 = 0`, not the weight `3` of `(0, 1)`.
