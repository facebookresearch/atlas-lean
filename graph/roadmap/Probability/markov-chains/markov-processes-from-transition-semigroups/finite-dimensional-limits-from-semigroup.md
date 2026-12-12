# Finite-dimensional limits from semigroups

Let $E$ be a nonempty compact metric space with its Borel sigma-algebra. Let $T(t)$ be a Feller Markov semigroup on $C(E,\mathbb R)$ with transition kernels $K_t$: $T(t)f(x)=\int f\,dK_t(x,\cdot)$, $T(0)=I$, and $t\mapsto T(t)f$ is continuous in the sup norm. For each $N$, let $X^N$ be a time-homogeneous discrete-time chain on $E$ with transition operator $T_N$ on bounded Borel functions and initial law $\mu_N$. Let $a_N\to+\infty$ with $a_N>0$. Suppose $\mu_N$ converges weakly to a Borel probability $\mu$, and for every $f\in C(E,\mathbb R)$ and every finite $S\ge0$,

$$\sup_{0\le u\le S}\|T_N^{\lfloor a_N u\rfloor}f-T(u)f\|_\infty\longrightarrow0.$$

For any finite list $0\le t_1<\cdots<t_k$, the law of $(X^N_{\lfloor a_Nt_1\rfloor},\ldots,X^N_{\lfloor a_Nt_k\rfloor})$ then converges weakly to the law at those times of the Markov process with kernels $K_t$ and initial law $\mu$. This limit is obtained by integrating the [path-space laws from fixed starting points](path-measure.md) against $\mu$. No convergence in a path topology is asserted.

To prove this, put $m_{N,i}=\lfloor a_Nt_i\rfloor$ and $d_{N,i}=m_{N,i+1}-m_{N,i}$. For continuous coordinate tests $f_1,\ldots,f_k$, set $g_{N,k}=g_k=f_k$, and work backwards:

$$g_{N,i}=f_i\,T_N^{d_{N,i}}g_{N,i+1},\qquad g_i=f_i\,T(t_{i+1}-t_i)g_{i+1}.$$

The chain's Markov property expresses the product integral as $\mu_N(T_N^{m_{N,1}}g_{N,1})$; the limit law gives $\mu(T(t_1)g_1)$. The $g_i$ are continuous, while the $g_{N,i}$ need only be bounded and Borel. In comparing the recursions, the Markov operator contracts the sup-norm error $g_{N,i+1}-g_{i+1}$. For the remaining fixed test $g_{i+1}$, evaluate the assumed estimate at $u_N=d_{N,i}/a_N$, for which $\lfloor a_Nu_N\rfloor=d_{N,i}$ and $u_N\to t_{i+1}-t_i$. Local uniformity and norm continuity of $T$ give convergence for that fixed test. Induction gives $g_{N,i}\to g_i$ uniformly for each $i$. The same contraction estimate and the convergence assumption at $t_1$ give $T_N^{m_{N,1}}g_{N,1}\to T(t_1)g_1$ uniformly. At $t_1=0$ both operators in this last comparison are identities. Weak convergence of $\mu_N$ now applies to the single continuous limit test $T(t_1)g_1$. The [product-test criterion](product-tests-on-compact-powers.md) finishes the argument.

## Depends on

- [Path-space measure of a Markov semigroup](path-measure.md)
- [Product tests on compact powers](product-tests-on-compact-powers.md)

## Proof depends on

- [Finite-dimensional distributions of a Markov chain](../finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)
- [Markov law at a finite set of times](finite-law.md)

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley, 1986, Chapter 4, §1, (1.10) for the finite laws, and §2, Theorem 2.5, p. 168, (2.24)–(2.26) for the backward Markov product argument. Theorem 2.6, pp. 168–169, treats the deterministically scaled discrete chains; the argument here uses their step powers directly and proves only convergence of finite-dimensional laws.
