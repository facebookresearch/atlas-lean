# Low-degree truncation, degree and linearity under the $p$-biased measure

Fix a bias $0 < p < 1$ and $n \ge 1$. Identify a set $x \subseteq [n] = \{1, \dots, n\}$ with the point of $\{0, 1\}^n$ whose coordinates equal to $1$ are those in $x$; the *$p$-biased measure* is $\mu^n_p(x) = p^{|x|} (1 - p)^{n - |x|}$, and for a set $I$ of coordinates $\mu^I_p$ is the same measure on $\mathcal{P}(I)$. Norms $\|f\|_q$ of functions $f : \mathcal{P}([n]) \to \mathbb{R}$ are the [$L^q$ norms under the $p$-biased measure](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-qnorm.md). Kindler's *biased Walsh products* are $\chi_S = (-1)^{|S|} \varphi_S$ for $S \subseteq [n]$, where $\varphi_S$ is the [$p$-biased character](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-pchar.md), and $\widehat{f}(S) = \mathbb{E}_{\mu^n_p}[f \chi_S]$ is $(-1)^{|S|}$ times the [$p$-biased Fourier coefficient](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-coeff.md) of $f$ at $S$.

For an integer $k \ge 1$,

$$f^{\le k} = \sum_{|S| \le k} \widehat{f}(S) \chi_S, \qquad f^{>k} = \sum_{|S| > k} \widehat{f}(S) \chi_S;$$

each term $\widehat{f}(S) \chi_S$, and so each of these sums, is the same with the characters $\varphi_S$ and their coefficients. The function $f$ has *degree at most $k$* when $f^{>k} = 0$, and is *linear* when $f^{>1} = 0$.

## Depends on

- [$p$-biased character](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-pchar.md)
- [$p$-biased Fourier coefficient](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-coeff.md)
- [$L^q$ norm under the $p$-biased measure](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-qnorm.md)

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Chapter 13, Definitions 13.3 and 13.4.
