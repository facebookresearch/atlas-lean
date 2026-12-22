# Lucas–Kraitchik–Lehmer criterion

An integer $n>1$ is prime if and only if each prime
factor $p$ of $n-1$ admits a base $a_p$ modulo $n$ satisfying $a_p^{n-1}=1$ but
$a_p^{(n-1)/p}\ne1$. The bases need not coincide, and the second test needs only inequality,
not a gcd computation.

## Sources

- C. Caldwell, [*Primality Proving*, §3.1](https://t5k.org/prove/prove3_1.html), Theorem 1 (sufficiency); necessity already follows from the ordinary Lucas witness.
