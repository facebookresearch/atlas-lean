# Endpoint-to-strong polarization

Assign a value $X(w)\in[0,1]$ to every binary history
$w$, with the value of each parent equal to the mean of its two children. Fix $0\lt \gamma<1$ and
$\tau>0$, and set $c=(2/\gamma^2)^4$. If $X(w)\lt \tau$, some child has value at most $X(w)/c$;
if $1-X(w)\lt \tau$, some child has distance from one at most $(1-X(w))/c$. Which child satisfies
these bounds may depend on $w$.

Suppose the root value is within $\lambda$ of zero or one. After $j$ independent fair draws, the
probability that the terminal value lies strictly between $\gamma^{2j}$ and $1-\gamma^{2j}$ is at
most $\lambda/\tau+(15/16)^j$. No additional condition is imposed in the middle of the interval.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.5.3, Lemmas 16.5.15–16.5.16, pp. 337–338. The source obtains λ/τ+α₂^t for some α₂<1 after t/2 steps. Here t=2j, the contraction divisor (2/γ²)^4 is a hypothesis and (15/16)^j is proved for a finite fair tree with no middle-region condition.
