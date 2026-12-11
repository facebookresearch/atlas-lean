# Hofstadter's G-sequence counts the lower Wythoff numbers

Let $\varphi$ be the golden ratio
and let $G$ be Hofstadter's $G$-sequence (OEIS A005206), the generalized Hofstadter function $F_2$
given by $G(0) = 0$ and $G(n) = n - G(G(n - 1))$ for $n \ge 1$. For all natural numbers $k$ and
$N$, $\lfloor k\varphi \rfloor \le N$ if and only if $k \le G(N)$. Equivalently, the positive
integers $k$ with $\lfloor k\varphi \rfloor \le N$ are exactly $1, \dots, G(N)$.

## Sources

- derived here, from the closed form $G(N) = \lfloor (N + 1)/\varphi \rfloor$ (`hofstadterF_two_eq_floor`). Compare Dekking, *On Hofstadter's G-Sequence*, Journal of Integer Sequences 26 (2023), Article 23.9.2, Equation (7), which Dekking obtains from a theorem of Kimberling and Stolarsky (Theorem 1 there): $G(n) = G(n - 1) + 1$ exactly when $n$ is a lower Wythoff number.
