# Translation invariance of g-expectations

Fix $T>0$. On a probability space $(\Omega,\mathcal F,P)$ let $(\mathcal F_t)_{t\ge 0}$ be the [augmented filtration](../is-augmented-brownian-filtration.md) of a standard real Brownian motion. Assume the filtration is complete and right-continuous. Write $L^2_t=L^2(\Omega,\mathcal F_t,P)$ for the real square-integrable random variables measurable at time $t$.

Let $\mathcal E_g$ be the [g-expectation](g-expectation.md) of a driver $g$. Thus for each fixed $(y,z)\in\mathbb R^2$, the process $g(\cdot,\cdot,y,z)$ is progressive and square integrable with respect to $P\otimes dt$ on $\Omega\times[0,T]$. The driver is uniformly Lipschitz in $(y,z)$ and satisfies $g(\omega,t,y,0)=0$ for all $\omega,t,y$.

**Theorem.** The following conditions are equivalent:

1. For every $X\in L^2_T$ and $c\in\mathbb R$, $\mathcal E_g[X+c]=\mathcal E_g[X]+c$.
2. For every $X\in L^2_T$, $c\in\mathbb R$ and $t\in[0,T]$, almost surely

    $$
    \mathcal E_g[X+c\mid\mathcal F_t]=\mathcal E_g[X\mid\mathcal F_t]+c.
    $$

3. The driver is independent of $y$: for $P\otimes dt$-almost every $(\omega,t)$, $g(\omega,t,y,z)=g(\omega,t,0,z)$ for all $y,z\in\mathbb R$.

## Depends on

- [Augmented Brownian filtration](../is-augmented-brownian-filtration.md): the information available at each time.
- [g-expectation](g-expectation.md): the driver and the initial and conditional values of its backward equation.

## Proof depends on

- [Existence and uniqueness for BSDEs with Lipschitz generators](../bsde-exists-unique.md): uniqueness for the equation with shifted driver $g(\omega,t,y-c,z)$.
- The proof also uses the three results listed under Expansion.

## Expansion

Give the following prerequisites their own pages:

- The conditional shift identity for a driver independent of $y$ (Jiang, Lemma 1.1(iv)): for $t\in[0,T]$, $X\in L^2_T$ and $\eta\in L^2_t$, almost surely

    $$
    \mathcal E_g[X+\eta\mid\mathcal F_t]=\mathcal E_g[X\mid\mathcal F_t]+\eta.
    $$

- Agreement of two g-expectations on $L^2_T$ implies agreement of their conditional expectations at each time (Jiang, proof of Theorem 3.1, (3.1)–(3.2)).
- Recovery of the driver at almost every time from solutions on short intervals with terminal values affine in the Brownian increment (Jiang, Lemma 2.1 with $p=1$).

## Sources

- L. Jiang, “Convexity, translation invariance and subadditivity for g-expectations and related risk measures”, *The Annals of Applied Probability* 18 (2008), 245–258, [IMS electronic reprint, arXiv:0801.3340v1](https://arxiv.org/abs/0801.3340v1), §1.2, (A1) and (A3), Definitions 1.1–1.2 and Lemma 1.1(iv) (reprint p. 3), Lemma 2.1 (p. 4) and §3.1, Theorem 3.1 and its proof, (3.1)–(3.7) (pp. 7–8). This is the case $d=1$ with the pointwise driver assumptions of the g-expectation definition.
