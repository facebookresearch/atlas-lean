# The halting-time mixture

Fix a standard effective enumeration $(M_n)_{n\in\mathbb N}$ of Turing machines, with $\mathbb N=\{0,1,\ldots\}$. Let $h(n)$ be the number of steps before $M_n$ halts on input $0$, counting an immediate halt as step $0$, and set $h(n)=\infty$ if it never halts.

On Cantor space with its fair-coin product measure $\Pr$, choose independent $\Pr$-almost computable random variables $\mathsf N,\mathsf C,\mathsf U,\mathsf V$. The index $\mathsf N$ takes values in the discrete space $\mathbb N$ with $\Pr(\mathsf N=n)=\pi_n:=4\cdot5^{-n-1}$ for every $n\in\mathbb N$. The bit $\mathsf C$ has $\Pr(\mathsf C=1)=1/3$ and $\Pr(\mathsf C=0)=2/3$. Each of $\mathsf U,\mathsf V$ is uniform on the Euclidean interval $[0,1]$. Define, for every $j\in\mathbb N$,

$$
\mathsf X_j=\frac{2\lfloor 2^j\mathsf V\rfloor+\mathsf C+\mathsf U}{2^{j+1}}
\quad\text{on }\{\mathsf V<1\},\qquad \mathsf X_j=1\quad\text{on }\{\mathsf V=1\}.
$$

Here $\lfloor\cdot\rfloor$ is the integer floor. Put $\mathsf X_\infty=\mathsf V$ and $\mathsf X=\mathsf X_{h(\mathsf N)}$. The halting-time mixture is the pair $(\mathsf X,\mathsf N)$. The endpoint convention keeps the observation in $[0,1]$ everywhere and does not affect its law.

## Remarks

Almost surely, $\mathsf X_j$ has the first $j$ digits of $\mathsf V$, then $\mathsf C$, then the digits of $\mathsf U$ in binary. In the infinite case all digits come from $\mathsf V$. To compute the digit at index $i\in\mathbb N$, numbered from zero, simulate $M_{\mathsf N}$ on input $0$ through step $i$ and determine whether it halts before, at, or after that step. This computes $\mathsf X$ almost surely without deciding whether the simulation ever halts.

For $j\in\mathbb N$, the law of $\mathsf X_j$ has a density $p_j$ relative to Lebesgue measure on $[0,1]$: for $x\in[0,1]$ take $p_j(x)=4/3$ if $\lfloor 2^{j+1}x\rfloor$ is even, and $p_j(x)=2/3$ otherwise. Indeed, the interval of length $2^{-j-1}$ containing the observation is chosen with probability $2^{-j}$ times the corresponding bit probability, and the observation is uniform within that interval. Set $p_\infty(x)=1$. Independence gives $p_{h(n)}$ as the density of the law of $\mathsf X$ given $\mathsf N=n$.

## Depends on

- [Almost computability on Polish spaces](almost-computability-on-polish-spaces.md)

## Sources

- N. L. Ackerman, C. E. Freer, and D. M. Roy, “On the Computability of Conditional Probability,” *Journal of the ACM* 66(3), Article 23 (2019), <https://doi.org/10.1145/3321699>. In arXiv v4, <https://arxiv.org/html/1005.3014v4#S7>: Section 7, equations (46)–(48), Proposition 7.1, Lemma 7.2, and equation (54).
