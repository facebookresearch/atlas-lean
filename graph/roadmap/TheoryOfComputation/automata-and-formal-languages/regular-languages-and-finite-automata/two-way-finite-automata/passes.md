# Passes

The terminal existential test on a vector $v$ with $d$ coordinates, where $d$ is the
`dimension`: there are integers $z_0, \dots, z_{k-1}$, where $k$ is the number of `witnesses`, such
that the `test` formula holds when variable $i$ is read as $v_i$ for $i < d$, as $z_{i-d}$ for
$d \le i < d + k$, and as $0$ for $i \ge d + k$. The free coordinates thus precede the bound integer
variables.
