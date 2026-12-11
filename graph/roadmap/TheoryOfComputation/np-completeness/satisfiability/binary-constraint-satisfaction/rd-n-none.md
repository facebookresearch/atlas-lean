# Unterminated vertex count

Let $r = (r_1, \dots, r_m)$ be a list of bits on which reading
a unary length prefix fails. Then for every Boolean state $v$ and all stack contents $S$ whose
stack $X$ holds $\mathrm{bit}(r_1), \dots, \mathrm{bit}(r_m)$, top first, $m + 1$ steps of the
BINARY CSP emitter lead from label $\mathrm{rdN}$ with state $v$ and stacks $S$ to label
$\mathrm{bad}$ with some state and some stacks that agree with $S$ on every stack other than $X$
and $N$.
