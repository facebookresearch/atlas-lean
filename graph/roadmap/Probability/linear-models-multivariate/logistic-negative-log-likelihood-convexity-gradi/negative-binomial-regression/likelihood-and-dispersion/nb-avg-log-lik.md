# Averaged joint negative binomial log-likelihood

For covariate rows $x_i$ with finitely many
entries, offsets $o_i$ and counts $y_i$ of a sample and $p = (\beta, \theta)$, the averaged joint
log-likelihood of the first $n$ observations is
$n^{-1}\sum_{i\lt n}\ell_\theta(y_i, x_i^\top\beta + o_i)$, where $\ell_\theta(y, \eta)$ denotes
$\sum_{j\lt y}\log(\theta+j) - \log y! + \theta\log\theta + y\eta - (y+\theta)\log(\theta+e^\eta)$ (for
$\theta > 0$ the log mass function at $y$ of the negative binomial law with shape $\theta$ and mean
$e^\eta$; see `log_negBinomialReal_exp_eq_nbLogPmf`). For $n = 0$ the average is $0$ ($0^{-1} = 0$).
Here $\log$ is the real logarithm extended by $\log 0 = 0$ and $\log x = \log|x|$ for $x < 0$.
