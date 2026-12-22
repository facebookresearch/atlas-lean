# Composing two maps preserving one and multiplication

Let $M,N,P$ be sets with a binary multiplication and a distinguished element denoted $1$ in each. Suppose $f:M\to N$ and $g:N\to P$ preserve multiplication and the distinguished element. Their composite is the map of the same kind from $M$ to $P$ given by $x\mapsto g(f(x))$. Neither associativity nor identity laws are assumed for the three multiplications.

Source: [Mathlib, `MonoidHom.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L795 "MonoidHom.comp").
