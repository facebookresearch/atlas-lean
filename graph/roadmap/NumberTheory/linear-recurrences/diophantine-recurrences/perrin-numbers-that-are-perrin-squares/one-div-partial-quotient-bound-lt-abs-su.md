# Lower bound for $|x - p/q|$ from bounded partial quotients

Let $x$ be an irrational real
number with continued fraction expansion $[a_0; a_1, a_2, \dots]$, where $a_0 = \lfloor x \rfloor$,
and with convergents $p_k / q_k$. Let $M$ and $N$ be natural numbers with $M < q_{N+1}$, and let $a$ be a real number with $a \ge a_j$ for every $1 \le j \le N + 1$.
Then

$$\left|x - \frac{p}{q}\right| > \frac{1}{(a + 2) q^2}$$

for all integers $p$ and $q$ with $0 < q < M$.

The source takes $a$ to be the maximum of $a_0, \dots, a_{N+1}$; since the bound weakens as $a$ grows and $a_0$ does not enter the convergent lower bound, any upper bound on $a_1, \dots, a_{N+1}$ suffices.

## Sources

- Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares Which Are Again Perrin*, INTEGERS 25 (2025), Article A70, Lemma 3.

The source assumes $q_N \le M$ and $a_0 \le a$; the version without those two hypotheses is derived here.
