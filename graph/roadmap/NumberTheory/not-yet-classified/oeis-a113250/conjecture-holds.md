# Odd-index terms of the OEIS A113250 recurrence are squares

Let
$a : \mathbb{N} \to \mathbb{Z}$ be given by $a(0) = -1$, $a(1) = 4$, $a(2) = 32$, $a(3) = 64$ and
$a(n + 4) = -4\,a(n + 3) + 64\,a(n + 1) + 256\,a(n)$. Then $a(2n + 1)$ is the square of an integer
for every $n \ge 0$. This was conjectured in a comment on OEIS A113250, in the entry's original
version by Creighton Dement, Nov 18 2005, for every sequence of the family to which `a` belongs (`a`
is the case $m = 4$).

## Sources

- OEIS A113250, https://oeis.org/A113250.
- Formal Conjectures, `FormalConjectures/OEIS/113250.lean` (commit 62f56e8e), https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/113250.lean.
