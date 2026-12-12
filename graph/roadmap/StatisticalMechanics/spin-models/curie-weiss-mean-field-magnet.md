# Curie–Weiss mean-field magnet

In the Curie–Weiss model every spin couples to every other with strength $J/N$. Its free energy per spin converges to a one-variable variational formula whose minimizers solve $m = \tanh(\beta(Jm + h))$, and at zero field it magnetizes spontaneously exactly when $\beta J > 1$.

Let $J > 0$, $h \in \mathbb{R}$, $\beta > 0$ and $N \ge 1$. For $\sigma \in \{-1, 1\}^N$ let

$$
H_N(\sigma) = -\frac{J}{2N} \Big( \sum_{i=1}^{N} \sigma_i \Big)^2 - h \sum_{i=1}^{N} \sigma_i, \qquad Z_N = \sum_{\sigma} e^{-\beta H_N(\sigma)}, \qquad f_N = -\frac{1}{\beta N} \ln Z_N .
$$

For $m \in [-1, 1]$ let $I(m) = \frac{1+m}{2}\ln\frac{1+m}{2} + \frac{1-m}{2}\ln\frac{1-m}{2}$, with $0 \ln 0 = 0$, and

$$
\varphi_{\beta, h}(m) = -\frac{J}{2} m^2 - h m + \frac{1}{\beta} I(m) .
$$

1. $\lim_{N \to \infty} f_N = \min_{m \in [-1, 1]} \varphi_{\beta, h}(m)$.
2. Every minimizer lies in $(-1, 1)$ and solves the mean-field equation $m = \tanh\big(\beta(J m + h)\big)$. For $h \neq 0$ the minimizer is unique and has the sign of $h$.
3. Let $h = 0$. If $\beta J \le 1$, then $m = 0$ is the only solution of $m = \tanh(\beta J m)$ and the unique minimizer. If $\beta J > 1$, the solutions are exactly $0$ and $\pm m^*(\beta)$ for a unique $m^*(\beta) \in (0, 1)$, and the minimizers are $\pm m^*(\beta)$.
4. The spontaneous magnetization $\lim_{h \downarrow 0} m(\beta, h)$, where $m(\beta, h)$ is the minimizer for $h > 0$, equals $m^*(\beta) > 0$ if $\beta J > 1$ and $0$ if $\beta J \le 1$. The critical temperature is $T_c = J / k_B$, and $m^*(\beta)^2 / \big(3(\beta J - 1)\big) \to 1$ as $\beta J \downarrow 1$.

For a lattice in which each site has $q$ nearest neighbours with coupling $J_1$, replacing the neighbours of a spin by their average gives the same equations with $J = q J_1$, so the mean-field approximation predicts $T_c = q J_1 / k_B$. That approximation is not exact for the lattice: in one dimension the [transfer-matrix solution](../exact-solutions/transfer-matrix-solution-of-the-ising-chain.md) has no transition at all.

## Depends on

- [Partition function of a finite system](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): $Z_N$ is the partition function of the finite system with states $\{-1,1\}^N$ and energies $H_N$

## Proof depends on

- [Partition function of a finite system](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): the grouping of $Z_N$ by the value of the total spin

## Expansion

Part 1: grouping configurations by $M = \sum_i \sigma_i$ gives $Z_N = \sum_{k=0}^{N} \binom{N}{k} \exp\big(\beta(J M^2/(2N) + h M)\big)$ with $M = 2k - N$; Stirling's bounds give $N^{-1}\ln\binom{N}{k} = -I(M/N) + O(N^{-1}\ln N)$ uniformly in $k$, and a sum of $N + 1$ terms is within a factor $N + 1$ of its largest term. Part 2: $I'(m) = \operatorname{artanh}(m)$ is infinite at $\pm1$, so minimizers are interior and critical; for $h > 0$, $\varphi(|m|) < \varphi(-|m|)$ whenever $m \neq 0$, and $m = 0$ is not critical since $\tanh(\beta h) \neq 0$, so every minimizer is positive; uniqueness then follows from the concavity of $\tanh$ on $[0, \infty)$. Part 3: $g(m) = \tanh(\beta J m) - m$ is odd, $g'(0) = \beta J - 1$, and $g$ is strictly concave on $(0, \infty)$. Part 4 uses continuity of the minimizer in $h$ and the expansion $\tanh x = x - x^3/3 + O(x^5)$. Subgoals for an expansion: the binomial entropy bound, the Laplace principle for a finite sum, and the analysis of the mean-field equation.

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete Mathematical Introduction*, Cambridge University Press, 2017, Ch. 2, "The Curie–Weiss model" (authors' online version): Definition 2.1, Eq. (2.2); Definition 2.4, Eq. (2.5); Proposition 2.5, Eq. (2.6); Theorem 2.2 and Eq. (2.12); Theorem 2.8, Eqs. (2.14)–(2.17); Theorem 2.9, Eq. (2.24). Their Hamiltonian includes the inverse temperature: it is this page's $\beta H_N$ with $2d\beta$ there equal to $\beta J$ here and their field equal to $\beta h$ here. [chapter](https://www.unige.ch/~velenik/smbook/Curie-Weiss_Model.pdf)
- P. Weiss, "L'hypothèse du champ moléculaire et la propriété ferromagnétique", *Journal de Physique Théorique et Appliquée* 6 (1907), 661–690. [doi:10.1051/jphystap:019070060066100](https://doi.org/10.1051/jphystap:019070060066100)
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Grundlehren der mathematischen Wissenschaften 271, Springer, 1985 (the Curie–Weiss model and its large deviations). [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2)
- L. Susskind, The Theoretical Minimum, Statistical Mechanics (Spring 2013), lectures 9 and 10, "The Ising model" and "Liquid-gas phase transition" (the mean-field approximation and the critical temperature). [lecture page](https://theoreticalminimum.com/courses/statistical-mechanics/2013/spring/lecture-10)
