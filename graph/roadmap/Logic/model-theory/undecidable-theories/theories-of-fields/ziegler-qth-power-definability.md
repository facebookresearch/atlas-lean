# Ziegler's definitions by $q$-th powers

Let $(E_i,S_i)_{i\ge0}$ be a [Ziegler valuation-controlled tower](ziegler-valuation-controlled-tower.md) for distinct primes $p,q$, with constant field $F$, polynomial subring $\mathbb F_p[t]\subseteq F$, and transcendental element $u=u_e$. Set $K_q=\bigcup_{i\ge0}E_i$ and $P_q(K_q)=\{x^q:x\in K_q\}$, including zero. Then $F\subseteq P_q(K_q)$ and $K_q\setminus P_q(K_q)=\bigcup_{i\ge0}S_i$. Moreover,

$$
F=\{a\in K_q:\ \forall b\in K_q\setminus\{0\},\ (1+b\in P_q(K_q)\land a^q+b^{-1}\in P_q(K_q))\Longrightarrow b\in P_q(K_q)\}.
$$

$$
\mathbb F_p[t]=\{r\in F:\ \forall r_1,r_2\in F,\ (r_1\ne r_2\land r_1+r_2=r)\Longrightarrow (u^q-r_1\in P_q(K_q)\lor u^q-r_2\in P_q(K_q))\}.
$$

These give a parameter-free definition of $F$ and a definition of $\mathbb F_p[t]$ with parameter $u$ in the first-order language of rings. Membership in $P_q(K_q)$ is expressed by existence of a $q$-th root, and any inverse in the displayed formula is taken only for a nonzero element and can be expressed by a multiplication equation.

## Depends on

- [Ziegler's valuation-controlled tower](ziegler-valuation-controlled-tower.md)

## Proof depends on

- The field $F$ is separably closed and has characteristic different from $q$, so each element of $F$ is a $q$-th power in $F$.
- A marked element cannot become a $q$-th power at any later stage, since its witness at that stage has value not divisible by $q$. Conversely each nonpower in the union occurs at step 2 after entering the tower, so it must be marked.
- For $a\in F$ and $b\ne0$, if both $1+b$ and $a^q+b^{-1}$ are powers in the union, their roots belong to some finite stage. At every later stage and for any witness valuation $v$, if $v(b)<0$ then $v(1+b)=v(b)$, and if $v(b)>0$ then $v(a^q+b^{-1})=-v(b)$. If $v(b)=0$, it is already divisible by $q$. Thus $b$ cannot be marked; step 3 supplies a marked counterexample for each $a\notin F$.
- The two-summand invariant forbids both shifts from being marked for a decomposition of an element of $\mathbb F_p[t]$, because two marked shifts would occur together at a sufficiently late stage. Step 4 supplies a decomposition with both shifts marked for each element of $F\setminus\mathbb F_p[t]$.

## Sources

- B. Tyrrell, “Finite undecidability in NIP fields,” *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; [arXiv:2210.12729v4](https://arxiv.org/pdf/2210.12729v4), §3, Lemma 3.6 and its proof, p. 6 of the arXiv version.
