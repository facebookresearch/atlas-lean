# Counting initial values that never leave a danger interval

For natural numbers $b \ge 2$ and $m \ge 3$, the number of $v$ with $b^m - b^2 \le v < b^m$ such that every term reachable from $v$ by base-$b$ comma successor steps is less than $b^m$, plus one, equals the number of pairs $(i, j)$ with $1 \le i \le b$, $0 \le j \le b$ and $\lfloor i(i+3)/2 \rfloor + ij \le b$.

Dougherty-Bliss and Ter-Saakov state this count (their Theorem 2) for $m \ge 2$, but it fails at $m = 2$: in base $3$ the values $3$ and $4$ never reach $9$ (from $3$ the comma sequence is $3, 4$, and $4$ has no comma successor), so the count plus one is $3$, while there are $2$ pairs. So the statement takes $m \ge 3$.

## Sources

- R. Dougherty-Bliss and N. Ter-Saakov, The comma sequence is finite in other bases, J. Integer Seq. 28 (2025), Article 25.5.5, Theorem 2.
