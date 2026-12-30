# A parity-dependent recurrence simulates a reverse tag system

Let $R=(\Sigma,\delta,d,W_0)$ be a reverse tag system with alphabet $\Sigma=\{s_1,\ldots,s_t\}$, where $t\ge1$, production map $\delta:\Sigma\times\Sigma\to\Sigma$, deletion map $d:\Sigma\to\mathbb N$, and initial word $W_0=q_1\cdots q_m$ of length $m\ge1$. Give a letter and an ordered pair their respective addresses

$$
\alpha(s_i)=4^{i+1}+2,\qquad \alpha(s_i,s_j)=2\alpha(s_i)+\alpha(s_j)\qquad(1\le i,j\le t).
$$

Set $c_0=\alpha(s_t,s_t)+2$. Define the initial lookup table of $B$ by $B(\alpha(s_i))=1-d(s_i)$ and $B(\alpha(s_i,s_j))=\alpha(\delta(s_i,s_j))$. Prescribe zero at every other index from $0$ through $c_0$, inclusive. For each $1\le j\le m$, prescribe $B(c_0+2j-1)=\alpha(q_j)$ and prescribe $B(c_0+2j)=0$ if $j<m$, or $2m-2$ if $j=m$. At each subsequent index $n$, use

$$
B(n)=\begin{cases}
B(n-2)+2B(B(n-1)),&n\text{ even},\\
B\bigl(2B(n-2-B(n-1))+B(n-2)\bigr),&n\text{ odd}.
\end{cases}
$$

**Theorem.** Count $W_0$ as step zero. For every integer $i\ge0$ for which the reverse tag system produces a word $w_1\cdots w_k$ at step $i$, put $N=c_0+2m+2i$. Then evaluation of $B$ succeeds through $N$, and

$$
B(N)=2k-2,\qquad B(N-2k+2j-1)=\alpha(w_j)\quad(1\le j\le k).
$$

With these initial conditions $B$ is calculable if and only if $R$ does not halt. If the next step after the word at $N$ fails because its output letter $y=\delta(w_1,w_k)$ has $d(y)>k$, evaluation succeeds through $N+2$, with $B(N+1)=\alpha(y)$ and $B(N+2)=2(k-d(y))$. Evaluation first fails at $N+3$.

## Depends on

- [Calculability of a nested recurrence](calculability-of-a-nested-recurrence.md)
- [Reverse tag simulation preserves Post 2-tag halting](post-2-tag-steps-by-reverse-tag-systems.md) — definition of the reverse tag step.

## Proof

The letter addresses are distinct and are $2$ modulo $8$, whereas pair addresses are $6$ modulo $8$. After subtracting $6$ from a pair address, its two set bits lie at positions $2i+3$ and $2j+2$ (numbering from zero); these have different parities and determine the ordered pair. The table is therefore unambiguous. All addresses are below $c_0$, and every address is $2$ modulo $4$, so $c_0$ is a multiple of four.

The initial conditions give the asserted values at step zero. Suppose they hold at $N$ for a word of length $k\ge1$. Since at most one letter is added at each step, $k\le m+i$, so the first word index $N-2k+1$ is at least $c_0+1$. The odd recurrence at $N+1$ uses the first letter at $N-1-B(N)=N-2k+1$ and the last at $N-1$. Its outer lookup is at the pair address $2\alpha(w_1)+\alpha(w_k)$ and returns $\alpha(y)$. All of these invocations are on nonnegative earlier indices. The even recurrence at $N+2$ then uses the earlier table entry $B(\alpha(y))$ and returns $2k-2+2(1-d(y))=2(k-d(y))$.

If $d(y)\le k$, this is the length code $2(k+1-d(y))-2$ for the new word. The odd-indexed suffix now contains the old word minus its first $d(y)$ letters, followed by $y$, giving the claimed invariant. If $d(y)>k$, the value at $N+2$ is at most $-2$. The odd recurrence at $N+3$ attempts the invocation at $N+1-B(N+2)\ge N+3$, which is not an earlier index. When deletion numbers are in $\{0,2\}$, the failing step has $k=1$, $B(N+2)=-2$, and the attempted invocation is at exactly $N+3$. If the system never halts, the induction gives successful evaluation at every index.

## Sources

- Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. Section 5 gives the recurrence, the address encoding, equation (5), the initial-condition table, and Theorem 5.1. The paragraph after Theorem 5.1 identifies the failure at the next odd index in the deletion-two case; the same argument gives the inequality above for an arbitrary deletion number exceeding the current length.
