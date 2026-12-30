# Oracle-computable Boolean matrices

Let $m,k\in\mathbb N$. A matrix with $m$ function arguments and $k$ number arguments consists of a single
[oracle program](../turing-degrees-and-the-turing-jump/oracle-code.md) with the following guarantee.
For every tuple of functions $f_0,\ldots,f_{m-1}:\mathbb N\to\mathbb N$ and every tuple of $k$ natural numbers,
[the program halts](../turing-degrees-and-the-turing-jump/oracle-eval.md) with output $0$ or $1$ on these inputs:

- The oracle answers a query $\langle i,t\rangle$ with $f_i(t)$ if $i<m$ and with $0$ otherwise. In particular,
  it always answers $0$ when $m=0$.
- The number tuple is encoded as a list in order. The empty list has code $0$; prepending $a$ to a list of code $c$
  gives code $1+\langle a,c\rangle$.

Here $\langle a,b\rangle$ is $b^2+a$ if $a<b$ and $a^2+a+b$ otherwise.
