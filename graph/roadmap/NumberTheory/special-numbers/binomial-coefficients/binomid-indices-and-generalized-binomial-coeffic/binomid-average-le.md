# The largest of the first $m$ averages is the largest average

Let $m \ge 0$ and let
$\eta = (e_1, e_2, \dots)$ be the lex-minimal extension of its first $m$ entries, with averages
$A_i = (e_1 + \dots + e_i)/i$ for $i \ge 1$. If $1 \le j \le m$ and
$A_j = \max \{A_i \mid 1 \le i \le m\}$, then $A_i \le A_j$ for every $i$. The source states this
for $i \ge 1$; at $i = 0$ the empty average is $0/0 = 0$ by Lean's convention, which is at most
the nonnegative $A_j$, so that case is included here.

## Sources

- Jonathan Caalim and Yu-ichi Tanaka, *Generalized Binomial Coefficients and the Monoid of Lexicographically Minimal Extensions*, INTEGERS 26 (2026), Article A113, Lemma 1.
