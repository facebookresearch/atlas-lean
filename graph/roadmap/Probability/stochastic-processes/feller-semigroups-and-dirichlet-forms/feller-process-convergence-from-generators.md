# Convergence of Feller processes from generator convergence

If Feller generators converge on a core of the limit generator and the initial laws converge, then the Feller processes converge in law in the Skorokhod space.

**Theorem (convergence of Feller processes).** Let $E$ be a locally compact separable metric space and let $X^n$ $(n\ge1)$ and $X$ be Feller processes on $E$ with cadlag paths, Feller semigroups $T^n_t$, $T_t$ on $C_0(E)$ and generators $A_n$, $A$. Let $D$ be a core for $A$. Assume that for every $f\in D$ there are $f_n\in\operatorname{dom}(A_n)$ with $\|f_n-f\|_\infty\to0$ and $\|A_nf_n-Af\|_\infty\to0$, and that the laws of $X^n_0$ converge weakly to the law of $X_0$. Then $\sup_{0\le t\le t_0}\|T^n_tf-T_tf\|_\infty\to0$ for every $f\in C_0(E)$ and $t_0<\infty$, and $X^n$ converges in distribution to $X$ in the Skorokhod space $D([0,\infty),E)$ with the $J_1$ topology. The same conclusion holds for discrete-time Markov chains $Y^n$ with transition operators $U_n$ and time scales $h_n\downarrow0$, with $A_n=h_n^{-1}(U_n-I)$ and $X^n_t=Y^n_{\lfloor t/h_n\rfloor}$.

## Expansion

Prove semigroup convergence from generator convergence on a core by the Trotter-Kato argument with resolvents. Deduce convergence of finite-dimensional distributions from semigroup convergence and the Markov property. Establish tightness in the Skorokhod space by Aldous's criterion, using that the generators control increments uniformly over stopping times. Handle the discrete-time case by comparing the chain with its Poissonized version.

## Depends on

- [Trotter-Kurtz: chain semigroups converge to a limit semigroup](../../markov-chains/markov-processes-from-transition-semigroups/trotter-kurtz-chain-semigroups-converge-to-a-lim.md)
- [Càdlàg realization by right limits of a compact Feller process](../../markov-chains/markov-processes-from-transition-semigroups/right-limit-realization-of-a-feller-process.md)

## Proof depends on

- [Trotter-Kurtz: chain semigroups converge to a limit semigroup](../../markov-chains/markov-processes-from-transition-semigroups/trotter-kurtz-chain-semigroups-converge-to-a-lim.md)
- [Semigroup convergence implies finite-dimensional convergence](../../markov-chains/markov-processes-from-transition-semigroups/semigroup-convergence-implies-finite-dimensional.md)
- [Aldous's tightness criterion](../../central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/is-tight-measure-set-array-polygon-of-al.md)

## Sources

- O. Kallenberg, Foundations of Modern Probability, 2nd ed., Springer (2002), Chapter 19, Theorem 19.25, <https://doi.org/10.1007/978-1-4757-4015-8>.
- S. N. Ethier and T. G. Kurtz, Markov Processes: Characterization and Convergence, Wiley (1986), Chapter 4, Section 4.2, <https://doi.org/10.1002/9780470316658>.
