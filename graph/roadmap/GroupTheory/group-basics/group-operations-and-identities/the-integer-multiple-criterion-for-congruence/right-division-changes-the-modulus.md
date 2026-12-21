# Right division changes the modulus

Let $K$ be a division semiring (addition is commutative, every nonzero element is multiplicatively invertible, and multiplication need not commute). Let $a,b,p,c\in K$ with $c\ne0$. Write $u\equiv v\pmod t$ when $it+u=jt+v$ for some nonnegative integers $i,j$, and write $u/c=uc^{-1}$. Then $a/c\equiv b/c\pmod p$ if and only if $a\equiv b\pmod{pc}$.

Source: Mathlib, [ModEq, line 25](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/ModEq.lean#L25 "AddCommGroup.div_modEq_div").
