# Repetend digits are symmetric under inverse indices

Let $n, b, x, j, j'$ be natural
numbers and $L \ge 1$, and suppose $b$ has multiplicative order $L$ modulo $n$. For $y, c \ge 0$
put $b_y = b^y \bmod n$ and $r_{y,c} = \lfloor b_y^{c+1}/n \rfloor \bmod b_y$, using
natural-number division with division by zero read as zero. When $n > 0$ and $b_y \ge 2$, this
is the $c$-th fractional digit of $1/n$ in base $b_y$, indexed from zero. If $\gcd(j, L) = 1$ and $j j' \equiv 1 \pmod L$, then
$r_{xj, j'} = r_{x, j}$.

## Sources

- R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025), Article A26, Lemma 6.
