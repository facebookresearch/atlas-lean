# Finite divisors for accepting runs of a two-register machine

Let $M$ be a deterministic two-register program on labels $0,\ldots,N$, where $N \ge 1$. Label $1$ is initial, label $0$ has no instruction, and each positive label has one instruction with targets among the labels. The registers take values in $\mathbb N$.

Consider the semigroup $S_M$ with generators

$$
C, A_1, a_1, A_2, a_2, c, d, h, z, q_0,\ldots,q_N.
$$

Its defining relations $L_M$ are as follows. The letter $z$ satisfies $xz=zx=z$ for every generator $x$. Each of $C,c$ commutes with each of $A_1,a_1$, and each of $d,h$ commutes with each of $A_2,a_2$. Also $dh=hd$. For every label $i$, including $0$, impose

$$
cq_i d=q_i h, \qquad Cq_i d=z.
$$

For an increment at $i$ with target $j$, impose the equation for the indicated register:

- Register $1$: $q_i=a_1 c q_j d$.
- Register $2$: $q_i=c q_j d a_2$.

For a test at $i$ with positive target $j$ (decrement) and zero target $k$ (no change), impose both equations for the indicated register:

- Register $1$: $a_1 q_i=c q_j d$ and $A_1 q_i=A_1 c q_k d$.
- Register $2$: $q_i a_2=c q_j d$ and $q_i A_2=c q_k d A_2$.

These are all the relations. In particular there is no relation setting $q_0$ equal to $z$. For $m \in \mathbb N$ write $W_m=C A_1 a_1^{2^m}q_1 A_2$, using the same notation for a word and its value in $S_M$.

**Theorem.** For this one presentation and every $m$:

- If the run from $(1;2^m,0)$ reaches $(0;0,0)$, then $W_m \ne z$ and the set of its two-sided divisors is finite. This set is $\{b\in S_M : W_m=xby \text{ for some } x,y\in S_M^1\}$, where either context may be absent.
- If that run is infinite, then $f(W_m)=f(z)$ for every homomorphism $f:S_M\to T$ into a periodic semigroup $T$, meaning that each element of $T$ has only finitely many distinct positive powers.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Semigroup presentations](../decision-problems-in-semigroups/presented-semigroup.md)
- [The element represented by a word](../decision-problems-in-semigroups/mk.md)
- [Zero and two-sided divisibility](nilpotent-and-0-simple-finite-semigroups.md)
- [Periodic semigroups](../word-problems-in-semigroup-varieties/semigroup-varieties-isoterms-and-zimin-words.md)

## Proof depends on

- [Equality in a presented semigroup by factor replacements in either direction](../decision-problems-in-semigroups/mk-eq-mk-iff-rewrites.md)

## Sources

- Mark Sapir, *Minsky Machines and Algorithmic Problems*, LNCS 9300, Springer, 2015, pp. 273–292, read as [arXiv:1504.07736v1](https://arxiv.org/abs/1504.07736v1), §3, pp. 4–5 for the register and state letters of $S_1(M)$, and §5, p. 8 for the input word $W_1(1;2^m,0)$. The presentation with paired clock letters $c,d$ and a record $h$ of matched pairs is a variant, not the survey's $S'_1(M)$. Both conclusions for this presentation are derived here.
