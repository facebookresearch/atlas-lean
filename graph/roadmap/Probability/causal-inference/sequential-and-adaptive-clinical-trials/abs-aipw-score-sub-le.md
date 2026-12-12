# Bounded deviation of the AIPW score from the predicted contrast

Let $\psi$ be the AIPW
score of an assignment event $T \subseteq \Omega$, a covariate
$X : \Omega \to \mathcal X$, an observed outcome $Y : \Omega \to \mathbb{R}$, a candidate
propensity $e : \mathcal X \to \mathbb{R}$ and candidate outcome regressions
$m_0, m_1 : \mathcal X \to \mathbb{R}$, and let $\varepsilon > 0$ and $\omega \in \Omega$. If
$\varepsilon \le e(X(\omega)) \le 1 - \varepsilon$, $|Y(\omega) - m_0(X(\omega))| \le 1$ and
$|Y(\omega) - m_1(X(\omega))| \le 1$, then

$$\bigl|\psi(\omega) - (m_1(X(\omega)) - m_0(X(\omega)))\bigr| \le \frac{1}{\varepsilon}.$$

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021), DOI 10.1214/20-AOS1991, [publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf), §4.2, Corollary 2, p. 1070 (outcomes and predictions in $[0,1]$, propensities in $[p_{\min},1-p_{\min}]$ and scale $2/p_{\min}$); the source does not state this bound separately.
