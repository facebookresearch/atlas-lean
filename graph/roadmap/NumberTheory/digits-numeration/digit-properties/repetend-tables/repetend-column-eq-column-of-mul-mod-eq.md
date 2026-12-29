# Columns $j$ and $j^{-1}$ of a repetend table match

Let $n$ and $L$ be natural numbers, and consider the repetend table of $1/n$ whose rows are the natural numbers $1 \le b < n$ coprime to $n$ of multiplicative order $L$ modulo $n$, and whose column $j$ holds the digits $\lfloor b^{j+1}/n \rfloor \bmod b$. If $j$ and $j'$ are natural numbers with $jj' \equiv 1 \pmod L$, then columns $j$ and $j'$ are equal as multisets (the congruence implies $\gcd(j, L) = 1$, and at $L = 0$ forces $j = j' = 1$).

## Sources

- R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025), Article A26, Theorem 2.

The source assumes $L \ge 1$, $\gcd(j, L) = 1$, and $j^2 \not\equiv 1 \pmod L$; the version using only $jj' \equiv 1 \pmod L$ (covering $L = 0$ and self-inverse columns) is derived here.
