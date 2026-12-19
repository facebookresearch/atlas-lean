# Equality of mean-time infima for sharp and randomized restart

Let the positive, possibly infinite completion time $T$ have positive probability of being finite.
Let $F_R$ be a probability law on $(0,\infty)$. Take i.i.d. trial pairs $(T_n,R_n)$, each with
product law $\mathcal L(T)\otimes F_R$. A trial succeeds when $T\le R$, including ties. Write
$V(F_R)$ for the mean elapsed time, $p(t)=\Pr(T\le t)$ and $b(t)=\mathbb E[\min(T,t)]$. If $\Pr(T\le
R)>0$ and $\mathbb E[\min(T,R)]\lt \infty$, then $V(F_R)=\mathbb E[\min(T,R)]/\Pr(T\le R)$ is finite
and equals $\int b(t)\,dF_R(t)/\int p(t)\,dF_R(t)$. The infimum over these protocols equals the
finite infimum of $b(t)/p(t)$ over fixed $t>0$ with $p(t)>0$. Any period attaining that infimum is
optimal among all admissible renewal protocols.

## Sources

- A. Pal and S. Reuveni, *First Passage Under Restart*, [pp. 2–3, Eqs. (1)–(4), and Supplemental Material §1, (1.1)–(1.5)](https://arxiv.org/pdf/1607.06048#page=2). The source uses strict success before a deadline and compares with an optimal period when one exists. Here completion wins a tie, the base time can be infinite, and the infima are compared without assuming attainment.
