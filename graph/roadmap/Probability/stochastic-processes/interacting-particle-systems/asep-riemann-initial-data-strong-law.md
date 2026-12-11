# Almost sure hydrodynamic limit of ASEP from two-sided Bernoulli product data

Fix $p\in[0,1]$ with $p\ne\frac12$, and let $(X_t)_{t\ge0}$ be the [one-dimensional simple exclusion process](asymmetric-simple-exclusion-process-definition.md) in which each particle waits an exponential time with parameter one and then attempts a jump one site to the right with probability $p$ or one site to the left with probability $1-p$. The jump is made only if the target site is vacant. Let $0\le b\le a\le1$, and let $X_0$ have the product distribution $\nu^{a,b}$ with $\nu^{a,b}(X_0(k)=1)=a$ for $k\le0$ and $\nu^{a,b}(X_0(k)=1)=b$ for $k>0$. For $h>0$, let $X^h_t(x)=X_{t/h}(k)$ for $x\in[hk,h(k+1))$, $k\in\mathbb Z$.

Then for each $t\ge0$, almost surely the measures $X^h_t(x)\,dx$ converge weakly to $u(x,t)\,dx$ as $h\to0$. That is, $\int\varphi(x)X^h_t(x)\,dx\to\int\varphi(x)u(x,t)\,dx$ for every continuous compactly supported $\varphi:\mathbb R\to\mathbb R$.

Here $u(x,0)=a$ for $x<0$ and $u(x,0)=b$ for $x>0$, and for $t>0$ the profile $u$ is as follows:

- If $p<\frac12$, then $u(x,t)=a$ for $x<(2p-1)(1-a-b)t$, and $u(x,t)=b$ for $x>(2p-1)(1-a-b)t$.
- If $p>\frac12$, then $u(x,t)=a$ for $x\le(2p-1)(1-2a)t$, and $u(x,t)=b$ for $x\ge(2p-1)(1-2b)t$. In between, for $(2p-1)(1-2a)t\le x\le(2p-1)(1-2b)t$,

  $$
  u(x,t)=\frac12\Bigl(1-\frac{x}{(2p-1)t}\Bigr).
  $$

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Expansion

State the following results of the source:

- The almost sure convergence of $t^{-1}S([ut],t)$ (Proposition 1, p. 550), by the coupling and priority construction of §2.1–2.2 and Liggett's subadditive ergodic theorem.
- The almost sure convergence of the rescaled particle counts $h\sum_{[x/h]<j\le[y/h]}X_{t/h}(j)$ to a nonrandom limit (Proposition 2, p. 551), and its convex form (Corollary 1, (9), p. 553).
- The weak-solution property of the limit density (Proposition 3, pp. 554–555).
- The identification of $u$ in the proof of Theorem 1 (p. 556), through the monotonicity in the initial data and the method of characteristics, with the existence and almost-everywhere uniqueness of the entropy weak solution (Theorem A.1, p. 559).

## Remarks

The source's claims beyond the statement above:

- Theorem 1 (p. 556) states that $u$ is the weak solution of $\partial_tu+(2p-1)\,\partial_x\bigl(u(1-u)\bigr)=0$ with initial data $u(\cdot,0)$ "satisfying the entropy condition" of Definition A.1 (p. 559). The source introduces that definition as follows: "Kruckov [3] introduced the notion of entropy; we give an equivalent definition [4], which describes the permissible jumps."
- The introduction (p. 546) says: "When the process starts from the particular configuration corresponding to $a = 1$ and $b = 0$, this problem is solved by Rost [9] when the particles move only in one direction to the nearest neighbor and by Liggett [7] for general transition probabilities."
- Reference [9] is H. Rost, *Non-equilibrium behaviour of a many particle process: density profile and local equilibria*, Z. Wahrsch. Verw. Gebiete 58 (1981), 41–53, [DOI](https://doi.org/10.1007/BF00536194).

For general bounded initial profiles, see the [hydrodynamic limit in probability](tasep-hydrodynamic-limit-burgers-equation.md).

## Sources

- A. Benassi and J.-P. Fouque, *Hydrodynamical limit for the asymmetric simple exclusion process*, Ann. Probab. 15 (1987), 546–560, [DOI](https://doi.org/10.1214/aop/1176992158):
  - §1.1–1.3, (1), (2), (4) and (7), pp. 546–548;
  - Corollary 2, p. 554;
  - Theorem 1 and its proof, p. 556;
  - the Appendix, Definition A.1, Theorem A.1 and the description of the profile, pp. 559–560.
