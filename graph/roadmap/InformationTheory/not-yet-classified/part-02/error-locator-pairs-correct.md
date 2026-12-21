# Decoding by error-locator pairs

Let $E,C,N$ be length-$n$ linear codes over a field,
with every coordinatewise product of an $E$-word and a $C$-word in $N$. Suppose
$e\lt \dim E$, $e\lt d(N)$ and $n-d(E)\lt d(C)$. If $r$ differs from $c\in C$ in at most $e$
positions, the equation $a r=b$ has a solution with $0\ne a\in E$ and $b\in N$. Every such
solution satisfies $a c=b$. The unique word of $C$ giving that product is $c$; equivalently,
$c$ is the unique word agreeing with $r$ wherever $a$ is nonzero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.12(1), (3)–(5), pp. 268–269. The exercise asks to justify the two-stage locator and erasure procedure. Here the four algebraic hypotheses give a nonzero locator and show that every valid locator uniquely identifies the nearby codeword on its nonzero positions; no computational cost is proved.
