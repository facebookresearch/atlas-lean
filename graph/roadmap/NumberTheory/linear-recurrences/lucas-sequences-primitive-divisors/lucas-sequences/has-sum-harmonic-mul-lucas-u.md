# Generating function of harmonic numbers times a Lucas sequence

Let $P$ and $Q \ne 0$ be integers with $D = P^2 - 4Q > 0$. Then there is $r > 0$ such that for every real $|x| < r$, $\sum_{n \ge 0} H_n U_n x^n = -\dfrac{\frac{2 - Px}{\sqrt D}\log\frac{2 - \sqrt D x - Px}{2 + \sqrt D x - Px} + x\log(1 - Px + Qx^2)}{2(1 - Px + Qx^2)}$, where $H_n$ is the $n$-th harmonic number and for integers $P$ and $Q \ne 0$, $U_n$ and $V_n$ are the Lucas sequences with $U_0 = 0$, $U_1 = 1$, $V_0 = 2$, $V_1 = P$ and $X_{n+2} = PX_{n+1} - QX_n$.

This corrects the sign of Kruchinin and Perminova's Theorem 3, stated for $R(a, b)$ ($A_{n+2} = aA_{n+1} + bA_n$; here $a = P$, $b = -Q$). Its eq. (11) prints the Hadamard product of $x/(1 - ax - bx^2)$ and $\log(x - 1)/(1 - x)$ as $\dfrac{\frac{2 - ax}{\sqrt{a^2 + 4b}}\log\frac{2 - \sqrt{a^2 + 4b}\,x - ax}{2 + \sqrt{a^2 + 4b}\,x - ax} + x\log(1 - ax - bx^2)}{2(1 - ax - bx^2)}$, which its proof takes as $\sum_n H_n F_n x^n$; the proof's own steps, the series coefficients ($x + \frac{3a}{2}x^2 + \cdots$) and the paper's two worked examples give that sum with the opposite sign, as stated here.

## Sources

- V. V. Kruchinin and M. Y. Perminova, Identities and Hadamard product of the generalized Fibonacci, Lucas, Catalan, and harmonic numbers, J. Integer Seq. 28 (2025), Article 25.8.8, Theorem 3.
