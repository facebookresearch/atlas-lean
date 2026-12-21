# Concentration of the product estimator

Let $G$ be a graph with $n \ge 1$ vertices $v_1, \dots, v_n$ and maximal degree $\Delta$, let $q > 2\Delta$, fix a proper $q$-colouring $x_0$ of $G$, and for $k = 0, \dots, n$ let $\mathcal X_k$ be the set of proper $q$-colourings $x$ of $G$ with $x(v_j) = x_0(v_j)$ for $j > k$, so that $|\mathcal X_0| = 1$, $\mathcal X_n$ is the set $\mathcal X$ of all proper $q$-colourings, and $|\mathcal X|^{-1} = \prod_k |\mathcal X_{k-1}|/|\mathcal X_k|$. Let $0 < \varepsilon \le 1$ and $\eta > 0$, and let $a = \lceil 27qn/(\eta\varepsilon^2) \rceil$. For each stage $k = 1, \dots, n$ draw $a$ samples from $\mathcal X_k$, with each sample's law within total-variation distance $\varepsilon/(6eqn)$ of the uniform distribution on $\mathcal X_k$, all samples of all stages independent, and let $W_k$ be the fraction of the stage-$k$ samples that lie in $\mathcal X_{k-1}$. Then the *product estimator* $W = \prod_k W_k$ satisfies

$$
\Pr\Big[(1-\varepsilon)\,|\mathcal X|^{-1} \le W \le (1+\varepsilon)\,|\mathcal X|^{-1}\Big] \ge 1 - \eta.
$$

## Proof depends on

- [Chebyshev's inequality](../../../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Freezing one vertex keeps a 1/(eq) fraction of the colorings](../../../markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/glauber-dynamics-for-proper-colorings/frozen-vertex-coloring-ratio.md)

## Expansion

- State and prove the general form: for stages with a distribution $\mu_k$ on a finite set $S$, an event $A_k \subseteq S$ and a number $r_k \ge b > 0$, with $a$ independent samples per stage, $\hat r_k$ the fraction of stage-$k$ samples in $A_k$ and $\hat R = \prod_k \hat r_k$: if $0 < \varepsilon \le 1$, $\eta > 0$, $|\mu_k(A_k) - r_k| \le \frac{\varepsilon}{6n} r_k$ for every $k$ and $48 n \le 5\eta\varepsilon^2 a b$, then $\Pr[(1-\varepsilon)\prod_k r_k \le \hat R \le (1+\varepsilon)\prod_k r_k] \ge 1 - \eta$; and show that the statement above is the case $A_k = \mathcal X_{k-1}$, $r_k = |\mathcal X_{k-1}|/|\mathcal X_k|$, $b = 1/(eq)$ (derived; not stated in the cited source).

## Sources

- D. A. Levin and Y. Peres, "Markov Chains and Mixing Times", American Mathematical Society, 2nd ed., 2017 ([authors' copy](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf)), §14.4.2, pp. 210–212: the proof of Theorem 14.14, (14.23)–(14.27) and the Chebyshev step that follows, where the samples come from Glauber dynamics on $\mathcal X_k$ run from $x_0$ for the number of steps that gives (14.23), and Lemma 14.16 ($|\mathcal X_{k-1}|/|\mathcal X_k| \ge 1/(eq)$ for $q > 2\Delta$). The general form in the Expansion is derived.
