# Four-term blocks preserve calculability

Let $R=(\Sigma,\delta,d,W_0)$ be a reverse tag system with finite alphabet $\Sigma=\{s_1,\ldots,s_t\}$, $t\ge1$, production map $\delta:\Sigma\times\Sigma\to\Sigma$, deletion map $d:\Sigma\to\{0,2\}$, and a nonempty initial word $W_0$ of length $m$. Let $B$ have the recurrence and initial conditions of the parity simulation, with letter addresses $\alpha(s_i)=4^{i+1}+2$, pair addresses $\alpha(s_i,s_j)=2\alpha(s_i)+\alpha(s_j)$, and $c_0=\alpha(s_t,s_t)+2$.

Give $A$ the same initial values as $B$ from $0$ through $c_0$. For each integer $n$ with $0\le n<m$, also prescribe the block

$$
\begin{aligned}
(&A(c_0+4n),A(c_0+4n+1),A(c_0+4n+2),A(c_0+4n+3))\\
&=\bigl(0,B(c_0+2n+1),0,2B(c_0+2n+2)\bigr).
\end{aligned}
$$

The overlapping prescription at $c_0$ agrees with the table, since $B(c_0)=0$. Beyond the initial conditions, use the fixed recurrence

$$
A(x)=A\bigl(x-4-A(A(x-4))\bigr)+4A\bigl(A(x-2)\bigr)+A\bigl(2A(x-4-A(x-2))+A(x-4)\bigr).
$$

**Theorem (Celaya and Ruskey).** With these initial conditions, $A$ is calculable if and only if $B$ is calculable. If $B$ is calculable, the displayed four-term block identity holds for every integer $n\ge0$.

## Depends on

- [Calculability of a nested recurrence](calculability-of-a-nested-recurrence.md)
- [A parity-dependent recurrence simulates a reverse tag system](parity-recurrence-simulates-reverse-tag-systems.md) — the recurrence and initialization of $B$.

## Proof depends on

- [A parity-dependent recurrence simulates a reverse tag system](parity-recurrence-simulates-reverse-tag-systems.md) — the word invariant and the halting criterion.

## Proof

Proceed in increasing order of the indices of $A$. At an even index $x$ after the initial conditions, the earlier even entries $A(x-2)$ and $A(x-4)$ are zero. Substituting them and $A(0)=0$ reduces the three summands to $A(x-4)$, $4A(0)$ and $A(0)$, all zero. The base values are supplied by the initial blocks. Below $c_0$ all nonzero table entries are at addresses congruent to $2$ modulo four. Thus every earlier entry at a multiple of four is zero.

Suppose $n\ge m$ and the reverse tag system has a nonempty word $w_1\cdots w_k$ at step $n-m$. Put $N=c_0+2n$. Now $1\le k\le n$, and the previous block stores $\alpha(w_k)$ and $2B(N)=4k-4$ in its odd slots. At $x=c_0+4n+1$ the first summand looks up $A(x-4-(1-d(w_k)))$, which is $A(x-3)$ or $A(x-5)$. Both indices are earlier even indices at least $c_0$. The second summand looks up $A(4k-4)$, at an earlier nonnegative multiple of four. Both summands vanish. The inner lookup in the third summand is at $c_0+4(n-k)+1$, an earlier symbol slot corresponding to $B(N-2k+1)=\alpha(w_1)$. The outer lookup is consequently the table entry at $2\alpha(w_1)+\alpha(w_k)$, giving $B(N+1)=\alpha(y)$ for $y=\delta(w_1,w_k)$.

At $x=c_0+4n+3$, the first summand is $A(x-4)=4k-4$ because $A(4k-4)=0$. The second summand is $4B(\alpha(y))$. To evaluate the third, put $h=x-4-\alpha(y)$ and $M=\alpha(s_t)$. Since $c_0=3M+2$, $h$ is nonnegative and earlier than $x$; also $h\equiv1\pmod4$. If $h\le c_0$, then $A(h)=0$ by the table; otherwise it is a symbol code from an earlier block. Hence $A(h)$ is even and lies in $[0,M]$. The outer argument $2A(h)+4k-4$ is a nonnegative multiple of four and is at most $2M+4k-4<x$, so the third summand is zero. The remaining sum is $2B(N+2)$ by the even recurrence for $B$. This computation of the block is valid whether or not the attempted reverse step has a successor word: it only uses the nonempty word at step $n-m$.

If $R$ runs forever, the block computations continue at every index and prove both the identity and calculability of $A$. If $R$ halts while attempting a transition, its current length is one and its selected deletion is two. The attempted transition's block therefore legally stores $2B(N+2)=-4$ at its final slot. At the next symbol slot $x'=c_0+4(n+1)+1$, the middle summand requires $A(A(x'-2))=A(-4)$. So $A$ is not calculable either. The two cases, together with the halting criterion for $B$, give the equivalence.

## Sources

- Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. Section 5 gives the encoding and word invariant. Section 6, equations (6) and (7) and Theorem 6.1, gives the fixed recurrence, the initial blocks, and the equivalence of calculability.
