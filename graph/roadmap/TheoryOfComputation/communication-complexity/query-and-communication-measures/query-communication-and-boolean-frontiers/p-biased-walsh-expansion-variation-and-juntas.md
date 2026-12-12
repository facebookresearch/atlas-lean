# $p$-biased Walsh expansion, variation and juntas

Fix a bias $0 < p < 1$. Identify a point of the cube with the set $x \subseteq [n] = \{1, \dots, n\}$ of its coordinates equal to $1$, and give $\mathcal{P}([n])$ the *$p$-biased measure* $\mu^n_p(x) = p^{|x|} (1 - p)^{n - |x|}$; for a set $I$ of coordinates, $\mu^I_p$ is the same measure on $\mathcal{P}(I)$. Inner products and norms of functions $f : \mathcal{P}([n]) \to \mathbb{R}$ are taken under $\mu^n_p$: $\langle f, g \rangle = \mathbb{E}[fg]$ and $\|f\|_q = \mathbb{E}[|f|^q]^{1/q}$.

- **Biased Walsh products.** The $i$-th biased Rademacher function is $\chi_{\{i\}}(x) = \sqrt{p/(1 - p)}$ if $i \notin x$ and $-\sqrt{(1 - p)/p}$ if $i \in x$, and $\chi_S = \prod_{i \in S} \chi_{\{i\}}$ for $S \subseteq [n]$. They form an orthonormal basis, so $f = \sum_S \widehat{f}(S) \chi_S$; for $p = \tfrac12$ they are the usual [Walsh characters](../../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md). For $k \ge 1$, $f^{\le k} = \sum_{|S| \le k} \widehat{f}(S) \chi_S$ and $f^{>k} = \sum_{|S| > k} \widehat{f}(S) \chi_S$; $f$ has degree $k$ when $f^{>k} = 0$, and is linear when $f^{>1} = 0$.
- **Averaging and variation.** For $I \subseteq [n]$, $\mathrm{Avg}_I[f](x) = \mathbb{E}_{z \sim \mu^I_p}[f((x \setminus I) \cup z)] = \sum_{S \cap I = \emptyset} \widehat{f}(S) \chi_S$, and the *variation* of $f$ on $I$ is

    $$\mathrm{Vr}_f(I) = \|f - \mathrm{Avg}_I[f]\|_2^2 = \sum_{S \cap I \ne \emptyset} \widehat{f}(S)^2.$$

    For Boolean $f$ it is twice the probability that $f$ differs at two random inputs agreeing outside $I$.
- **Restrictions and noise.** For $x \subseteq \overline{I} = [n] \setminus I$, the restriction $f_I[x] : \mathcal{P}(I) \to \mathbb{R}$ is $y \mapsto f(x \cup y)$. For $0 \le \delta \le 1$, $T_\delta[f] = \sum_S \delta^{|S|} \widehat{f}(S) \chi_S$: the expected value of $f$ after a random set of coordinates, each kept with probability $\delta$ independently, is kept and the others are redrawn from $\mu_p$.
- **Juntas.** A Boolean function $f : \mathcal{P}([n]) \to \{-1, 1\}$ is a *$J$-junta* if $f(x) = f(x \cap \mathcal{J})$ for all $x$, for some set $\mathcal{J}$ of at most $J$ coordinates; a $1$-junta is a dictatorship. It is an *$(\varepsilon, J)$-junta* if some $J$-junta $f'$ has $\Pr_{x \sim \mu^n_p}[f(x) \ne f'(x)] \le \varepsilon$.

## Depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Chapter 13, Definitions 13.1–13.4 and 13.6, the averaging projection, restrictions and the operator $T_\delta$.
