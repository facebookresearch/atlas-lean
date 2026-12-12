# Nash Implementation and Maskin Monotonicity

Throughout, $N=\{1,\dots,n\}$ is a finite set of agents and $A$ is a set of alternatives. Write $\mathcal{R}(A)$ for the set of orderings (complete and transitive relations) of $A$ and $\mathcal{L}(A)\subseteq\mathcal{R}(A)$ for the set of linear orders (antisymmetric orderings). A domain is a set $\mathcal{D}\subseteq\mathcal{R}(A)^N$ of preference profiles $R=(R_1,\dots,R_n)$; for an agent $i$ write $(R_i',R_{-i})$ for the profile obtained from $R$ by replacing $R_i$ with $R_i'$.

## Definition

**Social choice rules.** A *social choice function* on $\mathcal{D}$ is a map $f\colon\mathcal{D}\to A$, and a *social choice correspondence* is a map $F$ assigning to each $R\in\mathcal{D}$ a nonempty subset $F(R)\subseteq A$. A social choice function is *onto* if every alternative is chosen at some profile. It is *dictatorial* if there is an agent $d$ such that $f(R)\,R_d\,a$ for every $R\in\mathcal{D}$ and every $a\in A$; on $\mathcal{L}(A)^N$ this means $f(R)$ is always the top alternative of $R_d$.

**Strategy-proofness.** A social choice function $f$ is *strategy-proof* if for every agent $i$, every $R\in\mathcal{D}$ and every $R_i'$ with $(R_i',R_{-i})\in\mathcal{D}$,

$$f(R)\;R_i\;f(R_i',R_{-i}).$$

**Maskin monotonicity.** The lower contour set of $a$ at $R_i$ is $L(a,R_i)=\{b\in A : a\,R_i\,b\}$. A social choice correspondence $F$ is *Maskin monotonic* if for all $R,R'\in\mathcal{D}$ and every $a\in F(R)$,

$$L(a,R_i)\subseteq L(a,R_i')\ \text{for all }i\in N\implies a\in F(R').$$

For a social choice function this reads: if $f(R)=a$ and no agent's lower contour set of $a$ shrinks from $R$ to $R'$, then $f(R')=a$. On $\mathcal{L}(A)^N$ this condition is also called strong positive association.

**No veto power.** $F$ satisfies *no veto power* if, whenever $R\in\mathcal{D}$, $a\in A$ and an agent $i$ are such that $a\,R_j\,b$ for every $b\in A$ and every $j\ne i$, then $a\in F(R)$.

**Mechanisms and Nash implementation.** A *mechanism* is a tuple $\Gamma=(M_1,\dots,M_n,g)$ of nonempty message sets $M_i$ and an outcome function $g\colon M\to A$, where $M=M_1\times\dots\times M_n$. A message profile $m\in M$ is a *Nash equilibrium* of $\Gamma$ at $R$ if $g(m)\,R_i\,g(m_i',m_{-i})$ for every agent $i$ and every $m_i'\in M_i$; write $\mathrm{NE}(\Gamma,R)$ for the set of Nash equilibria. The mechanism $\Gamma$ *Nash implements* $F$ if

$$g\big(\mathrm{NE}(\Gamma,R)\big)=F(R)\qquad\text{for every }R\in\mathcal{D},$$

and $F$ is *Nash implementable* if some mechanism Nash implements it. Since $F(R)$ is nonempty, implementation requires equilibria to exist at every profile.

**Random decision schemes.** For finite $A$, let $\Delta(A)$ be the set of probability distributions on $A$. A *decision scheme* is a map $d\colon\mathcal{L}(A)^N\to\Delta(A)$; write $d(P)(a)$ for the probability of $a$ at the profile $P$. For $P_i\in\mathcal{L}(A)$ let $U(a,P_i)=\{b\in A : b\,P_i\,a\}\cup\{a\}$. The scheme is *strategy-proof* (in the stochastic dominance sense) if for every agent $i$, all $P\in\mathcal{L}(A)^N$, $P_i'\in\mathcal{L}(A)$ and $a\in A$,

$$\sum_{b\in U(a,P_i)}d(P)(b)\ge\sum_{b\in U(a,P_i)}d(P_i',P_{-i})(b),$$

equivalently, truthful reporting maximizes expected utility for every utility function representing $P_i$. It is *ex post efficient* if $d(P)(a)=0$ whenever some $b$ satisfies $b\,P_i\,a$ for every $i$. It is a *random dictatorship* if there are weights $\lambda_i\ge 0$ with $\sum_i\lambda_i=1$ such that $d(P)(a)=\sum_{i : t(P_i)=a}\lambda_i$ for all $P$ and $a$, where $t(P_i)$ is the top alternative of $P_i$.

## Depends on

None beyond orderings, finite products and probability distributions on finite sets.

## Sources

- Eric Maskin, "Nash Equilibrium and Welfare Optimality", *The Review of Economic Studies* 66(1):23–38, 1999, [doi:10.1111/1467-937x.00076](https://doi.org/10.1111/1467-937x.00076).
- Eric Maskin and Tomas Sjöström, "Implementation Theory", in *Handbook of Social Choice and Welfare*, Vol. 1, Ch. 5, pp. 237–288, 2002, [doi:10.1016/s1574-0110(02)80009-1](https://doi.org/10.1016/s1574-0110(02)80009-1).
- Allan Gibbard, "Manipulation of Schemes that Mix Voting with Chance", *Econometrica* 45(3):665–681, 1977, [doi:10.2307/1911681](https://doi.org/10.2307/1911681).
- Salvador Barberà, "An introduction to strategy-proof social choice functions", *Social Choice and Welfare* 18(4):619–653, 2001, [doi:10.1007/s003550100151](https://doi.org/10.1007/s003550100151).
