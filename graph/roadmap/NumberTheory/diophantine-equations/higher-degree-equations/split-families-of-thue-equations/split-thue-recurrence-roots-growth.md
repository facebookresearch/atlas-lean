# Growth of the roots of a split Thue family

Let $(d, G, \gamma, \delta)$ be a split Thue
recurrence family with $\gamma_1 > 0$. Let $\alpha_i(n)$ ($i, n \in \mathbb{N}$) be reals for which
there is $N$ such that for all $n \ge N$ and $1 \le i \le d$,
$\prod_{k=1}^{d} (\alpha_i(n) - G_k(n)) = 1$
and $|\alpha_i(n) - G_i(n)| < 1/2$. Then there are $c > 0$ and $N'$ such that for all $n \ge N'$
and $1 \le i \le d$ we have $|\alpha_i(n)| \ge c \gamma_i^n$, and for every $1 \le j \le d$ with
$j \ne i$ both $|\alpha_i(n) - \alpha_j(n)|$ and $|\alpha_i(n) - G_j(n)|$ are at least
$c |\delta_d|^n$ if $\{i, j\} = \{d - 1, d\}$, and at least $c \max(\gamma_i, \gamma_j)^n$
otherwise.

## Remarks

The source's claims beyond the statement above. Hilgart names the roots of $f_n(x) = (x - G_1(n)) \cdots (x - G_d(n)) - 1$ as $\alpha^{(1)}, \dots, \alpha^{(d)}$, so that $\alpha^{(i)}$ should lie near $G_i(n)$ (Section 2, p. 5). His Lemma 1, p. 5, which proves these roots real and gives each $\alpha^{(i)} - G_i(n)$ asymptotically, is [Asymptotics of the roots of a split Thue family](split-thue-recurrence-roots-asymptotic.md).

## Sources

- Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence Sequences as Factors*, INTEGERS 25 (2025), Article A35, Lemma 2 (p. 7), including its last sentence (the same bounds with $\alpha^{(j)}$ replaced by $G_j(n)$); Lemma 1 (Section 2, p. 5). $\Omega$ is the paper's lower-bound notation: $|f(n)| \ge c\,g(n)$ for large $n$.
