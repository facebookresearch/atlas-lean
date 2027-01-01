# The generating function of the total progeny is a least solution

Let $\nu$ be a probability measure on $\mathbb N=\{0,1,\ldots\}$ (the offspring law) with generating function $f(s)=\sum_{k\ge0}\nu(\{k\})s^k$, where $s^0=1$ also for $s=0$, and let $N\in\{1,2,\ldots\}\cup\{\infty\}$ be the total number of individuals, the first one included, of a Galton–Watson process with this offspring law that starts from one individual. For $z\in[0,1]$ put

$$
F(z)=\mathbb E[z^N;N<\infty].
$$

Then $F(z)$ is the least solution in $[0,1]$ of the equation $F=z f(F)$. More precisely, the numbers $F_0=0$, $F_{n+1}=zf(F_n)$ increase to $F(z)$, and $F_n=\mathbb E[z^N;Z_n=0]$, where $Z_n$ is the size of generation $n$ and $Z_0=1$.

For $z=1$ this is the statement on the [extinction probability](../galton-watson-process/is-least-extinction-prob.md), as $N$ is finite exactly when the process dies out.

## Depends on

- [Law of the generation size](../galton-watson-process/law.md)

## Proof depends on

- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md), for the limit of the $F_n$

## Expansion

Look for the equation in a textbook on branching processes and cite it with an exact locator.

## Related results

- [Mean total progeny equals $1/(1-m)$](mean-total-progeny-eq.md)

## Sources

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, Chapter I (not read; unverified): background, for generating functions of branching processes.
- The statement in this form and its proof are derived here.
