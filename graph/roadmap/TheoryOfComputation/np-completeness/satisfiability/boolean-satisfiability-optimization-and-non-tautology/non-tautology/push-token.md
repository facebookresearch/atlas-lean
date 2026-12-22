# Push token in NON-TAUTOLOGY

In NON-TAUTOLOGY: one step of the postfix reader on a token: `(0, x)` pushes the variable `u_x`; `(1, _)` replaces the top subexpression `a` by its negation; `(2, _)`, `(3, _)` and `(4, _)` replace the top two, `b` above `a`, by `a ∧ b`, `a ∨ b` and `a → b`. `none` records a stack underflow or an unknown token code, and stays `none`.
