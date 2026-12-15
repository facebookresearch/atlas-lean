# The steady state as a short-range Gibbs state on the code

Under the symbolic code the steady state becomes a one-dimensional Gibbs state whose interaction is the logarithm of the unstable Jacobian and decays exponentially with distance.

**Lemma.** Let $(M, \Phi, i)$ be a [time-reversible dissipative transitive Anosov system](time-reversible-anosov-nonequilibrium-steady-state.md), let $\mathcal E$ be a Markov pavement with its [symbolic code](time-reversible-markov-pavement-and-symbolic-code.md) $X : \mathcal C \to M$, and let $\Lambda_u$, $\Lambda_{u,\tau}$ be as in [time reversal exchanges the stable and unstable Jacobians](time-reversal-exchanges-the-jacobians.md).

1. A function $F$ smooth on $M$ pulls back to a function on $\mathcal C$ of the form $\sum_{k \ge 1}\Phi_k(j_{-k}, \ldots, j_k)$ with $|\Phi_k| \le \varphi e^{-\lambda k}$ for some $\varphi, \lambda > 0$. In particular $h^+(j) = \log \Lambda_u(X(j))$ has such a representation, so the interaction it defines is of short range.
2. (Sinai.) The SRB measure $\mu_+$ is the image under $X$ of the Gibbs state of the one-dimensional chain on $\mathcal C$ with formal Hamiltonian $\sum_{k \in \mathbb Z} h^+(\vartheta^k j)$, whose configurations are constrained by the transition matrix.
3. For $T \ge \tau/2$ let $\mathcal E_T = \bigvee_{k=-T}^{T}\Phi^{-k}\mathcal E$, let $E_q$ be its rectangles, $q$ ranging over the admissible words of length $2T+1$, and let $x_q \in E_q$. The distribution
    
    $$
    \mu_{T,\tau}(F) = \frac{\sum_q \Lambda_{u,\tau}(x_q)^{-1} F(x_q)}{\sum_q \Lambda_{u,\tau}(x_q)^{-1}}
    $$
    
    satisfies $\mu_{T,\tau}(F) \to \mu_+(F)$ for every smooth $F$ as $\tau \to \infty$ with $T \ge \tau/2$. Changing the point chosen in a rectangle changes its weight by a factor between $B^{-1}$ and $B$ for a constant $B$ independent of $T$, by part 1.
4. The $\mu_+$-probability of the configurations agreeing with a given admissible word on $[-\tau/2, \tau/2]$ equals the ratio of $e^{-\sum^* h^+_X}$ at that word to the sum of the same quantity over all admissible words there, times a factor $P$ with $B_1^{-1} < P < B_1$ for a constant $B_1$ independent of the word and of $\tau$.

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md)
- [A time-reversible Markov pavement and its symbolic code](time-reversible-markov-pavement-and-symbolic-code.md)
- [Time reversal exchanges the stable and unstable Jacobians](time-reversal-exchanges-the-jacobians.md)

## Proof depends on

None.

## Sources

- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: §1, equations (1.4)–(1.10) with the remark that follows them, which attribute parts 2 and 3 to Sinai, and §3, equations (3.4)–(3.5) for part 4, which that section takes from the general theory of one-dimensional Gibbs distributions.
- D. Ruelle, *Thermodynamic Formalism*, Encyclopedia of Mathematics and its Applications 5, Addison-Wesley, 1978, the chapters on one-dimensional Gibbs states with exponentially decaying interactions, the reference the above gives for part 4.
- R. Bowen, [*Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*](https://doi.org/10.1007/BFb0081284), Lecture Notes in Mathematics 470, Springer, 1975, Chapters 1 and 4 (Gibbs states of a subshift of finite type, and the measure of the potential $-\log\Lambda_u$).
