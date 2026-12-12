# Donsker-Varadhan large deviations for empirical measures of Markov chains

Empirical measures of a uniformly ergodic Markov chain satisfy a large deviation principle whose rate function is a variational expression in the transition kernel, the Donsker-Varadhan rate.

**Theorem (Donsker and Varadhan).** Let $E$ be a compact metric space and $\pi$ a Feller transition kernel on $E$ satisfying the uniformity condition that there are $N\ge1$ and $c>0$ with $\pi^N(x,\cdot)\ge c\,\pi^N(y,\cdot)$ for all $x,y\in E$. Let $(X_k)_{k\ge0}$ be the discrete-time Markov chain with kernel $\pi$ started at $x\in E$, and let $L_n=n^{-1}\sum_{k=0}^{n-1}\delta_{X_k}$. Then the laws of $L_n$ satisfy a large deviation principle on the space of probability measures on $E$ with the weak topology, speed $n$, uniformly in the starting point $x$, with the good convex rate function

$$
I(\nu)=-\inf_{u\in C(E),\,u>0}\int_E\log\frac{\pi u}{u}\,d\nu,\qquad \pi u(x)=\int_Eu(y)\,\pi(x,dy).
$$

Equivalently, $I(\nu)$ is the infimum of $\int_EH(q(x,\cdot)\mid\pi(x,\cdot))\,\nu(dx)$ over transition kernels $q$ that leave $\nu$ invariant.

## Expansion

The upper bound uses the exponential martingales $\prod_{k<n}u(X_{k+1})/\pi u(X_k)$: Chebyshev's inequality yields $P(L_n\in F)\lesssim\exp(-n\inf_F\int\log(u/\pi u)\,d\nu)$ up to boundary terms, and a minimax argument over $u$ gives $\inf_FI$ on compact $F$, which suffices by compactness of $E$. The lower bound changes measure to a Markov kernel with invariant law $\nu$ and applies the ergodic theorem, computing the relative entropy cost. Pages needed: the exponential martingale, the minimax lemma, and the change-of-kernel lower bound.

## Depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Sanov's theorem](../sanov-s-theorem/satisfies-ldp-sample-empirical-measure.md)

## Proof depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Sanov's theorem](../sanov-s-theorem/satisfies-ldp-sample-empirical-measure.md)

## Sources

- M. D. Donsker and S. R. S. Varadhan, Asymptotic evaluation of certain Markov process expectations for large time, I, Communications on Pure and Applied Mathematics 28(1) (1975), 1-47, main theorem, <https://doi.org/10.1002/cpa.3160280102>
- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 6 (The LDP for Abstract Empirical Measures), <https://doi.org/10.1007/978-1-4612-5320-4>
