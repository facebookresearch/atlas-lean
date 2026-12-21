# An integer linear combination equal to the greatest common divisor

For all integers $x,y$, the extended Euclidean algorithm gives integer coefficients $A(x,y),B(x,y)$ satisfying $\gcd(x,y)=xA(x,y)+yB(x,y)$, with the greatest common divisor taken nonnegative, including $\gcd(0,0)=0$.

Source: Mathlib, [GCD, line 172](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/GCD.lean#L172 "Int.gcd_eq_gcd_ab").
