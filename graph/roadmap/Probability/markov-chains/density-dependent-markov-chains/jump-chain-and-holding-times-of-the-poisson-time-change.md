# Jump chain and holding times of the Poisson time-change path

Let $X^N$ be the path of [the bounded lattice time-change equation](poisson-clock-construction-on-the-lattice.md), with dimension $d\ge 1$, scale $N\ge 1$, finite set $\Lambda\subseteq\mathbb Z^d\setminus\{0\}$, bounded continuous rate functions $\beta_l\ge 0$, independent unit-rate Poisson processes $(Y_l)_{l\in\Lambda}$ and independent starting point $X^N_0$. Write $\lambda(x)=N\sum_{l\in\Lambda}\beta_l(x)$, and let $q$ be the matrix on the countable set $N^{-1}\mathbb Z^d$ with

$$q(x,y)=\begin{cases}N\beta_l(x)&\text{if }y=x+l/N\text{ for some }l\in\Lambda,\\ 0&\text{for every other }y\ne x,\end{cases}\qquad q(x,x)=-\lambda(x).$$

This is well defined because distinct $l\in\Lambda$ give distinct points $x+l/N$.

Let $J_0=0$, let $J_1<J_2<\cdots$ be the jump times of $X^N$ in increasing order, and set $J_{n+1}=\infty$ when $X^N$ has at most $n$ jumps. For $n\ge 0$ put $Z_n=X^N_{J_n}$ if $J_n<\infty$ and $Z_n=Z_{n-1}$ otherwise, and put $S_{n+1}=J_{n+1}-J_n$ if $J_n<\infty$ and $S_{n+1}=\infty$ otherwise.

Then the joint law of $(Z_n)_{n\ge 0}$ and $(S_{n+1})_{n\ge 0}$, on sequences of states and of holding times in $[0,\infty]$, is a [minimal CTMC input law](../finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/has-minimal-ctmcinput-law.md) for the rate matrix $q$, with exit rates $\lambda$ and initial law the law of $X^N_0$. That is: $Z_0$ has the law of $X^N_0$, and the jump chain moves from $x$ to $y\ne x$ with probability $q(x,y)/\lambda(x)$ when $\lambda(x)>0$ and stays at $x$ when $\lambda(x)=0$; given the whole sequence $(Z_n)$, the holding times $S_1,S_2,\dots$ are independent, and $S_{n+1}$ has the exponential law of rate $\lambda(Z_n)$ when $\lambda(Z_n)>0$ and equals $\infty$ when $\lambda(Z_n)=0$.

Equivalently, for every $n\ge 0$, conditionally on $Z_0,S_1,Z_1,\dots,S_n,Z_n$ and on $Z_n=x$:

- if $\lambda(x)=0$, then $S_{n+1}=\infty$ and $Z_{n+1}=x$;
- if $\lambda(x)>0$, then $S_{n+1}$ has the exponential law of rate $\lambda(x)$, $Z_{n+1}=x+l/N$ with probability $N\beta_l(x)/\lambda(x)$ for each $l\in\Lambda$, and $S_{n+1}$ and $Z_{n+1}$ are independent.

If $\Lambda$ is empty, then $\lambda\equiv 0$, every state is absorbing and $X^N$ is constant.

## Depends on

- [Poisson clock construction of bounded lattice jump paths](poisson-clock-construction-on-the-lattice.md)
- [Has Minimal CTMCInput Law](../finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/has-minimal-ctmcinput-law.md)

## Proof depends on

- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md)
- [Independent interarrival times of a Poisson process](../../point-processes/poisson-processes/i-indep-fun-interarrival.md)
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Competing exponential clocks](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)

## Sources

- D. F. Anderson, *A modified next reaction method for simulating chemical systems with time dependent propensities and delays*, [arXiv:0708.0370v2](https://arxiv.org/abs/0708.0370v2) (2007), §II, the paragraph before Algorithm 1 and Algorithm 1, steps 4–6 (the time to the next reaction is exponential with the total propensity as parameter, and the next reaction is the $k$th with probability its propensity over the total, drawn from two independent uniform numbers), and §III, equation (4) and the second paragraph after Definition 1 (for the time-change representation driven by independent unit-rate Poisson processes, the time until one of them fires and which one fires form one step of that algorithm, and the loss of memory of the Poisson processes makes successive steps independent of earlier ones). Published version: <https://doi.org/10.1063/1.2799998> (not read; unverified). Here the propensities are $N\beta_l(x)$ and the jumps $l/N$; the absorbing case $\lambda(x)=0$ and the empty $\Lambda$ are derived here.
- D. F. Anderson and T. G. Kurtz, [*Continuous time Markov chain models for chemical reaction networks*](https://doi.org/10.1007/978-1-4419-6766-4_1), in H. Koeppl, G. Setti, M. di Bernardo and D. Densmore (eds.), *Design and Analysis of Biomolecular Circuits*, Springer, New York (2011), pp. 3–42; author's copy: <https://people.math.wisc.edu/~dfanderson/papers/SURVEY_AndKurtz.pdf>. §2.2, equations (2.5)–(2.6): a Markov chain on $\mathbb Z^d$ with intensities $\lambda_l$ and jumps $\zeta_l$ is written as the time-change equation driven by independent unit Poisson processes, solved jump by jump when $\sum_l\lambda_l(x)<\infty$. §2.4, equations (2.8)–(2.10): the form driven by one unit Poisson process at the total rate, with independent uniform marks choosing the jump with probability $\lambda_l/\lambda_0$, has the same distribution as the solution of the time-change equation. §2.6: that form is the embedded chain method, also called the direct method or stochastic simulation algorithm. Here $\lambda_l(x)=N\beta_l(x)$ and $\zeta_l=l/N$, the classical scaling of §3.2.
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Chapter 6, §4, the lattice generator (4.1), the time-change equation (4.2) and Theorem 4.1(b)–(c), pp. 326–328; Chapter 4, §2, equations (2.1)–(2.3), pp. 162–163, for the bounded-rate construction with exponential holding times and the absorbing case (not read; unverified).
