# Bergman expansions of the Fibonacci numbers

Let $n \in \mathbb{N}$ and write $F_m$ for the $m$-th Fibonacci number, with $F_0 = 0$ and $F_1 = F_2 = 1$. Let $S$ be a finite set of integers with no two
consecutive elements (a Bergman expansion). If the base phi value of $S$ is $F_{2n}$, then
$S = \{t + 4j : 0 \le j < n\}$ for some integer $t$. If the base phi value of $S$ is
$F_{2n+1}$, then $S = \{t\} \cup \{t + 3 + 4j : 0 \le j < n\}$ for some integer $t$.

For $n \ge 1$, read from the highest to the lowest position, these are the digit words $(1000)^{n-1}1$ and
$(1000)^{n-1}1001$; the position of the radix point is not determined.

## Sources

- Michel Dekking and Ad van Loon, *Counting Base Phi Representations*, Fibonacci Quarterly 62 (2024), Article 62-2/dekking11102023, Proposition 3.1.

The source assumes $n \ge 1$; the case $n = 0$ ($F_0 = 0$ giving $S = \emptyset$ and $F_1 = 1$ giving $S = \{0\}$) is derived here.
