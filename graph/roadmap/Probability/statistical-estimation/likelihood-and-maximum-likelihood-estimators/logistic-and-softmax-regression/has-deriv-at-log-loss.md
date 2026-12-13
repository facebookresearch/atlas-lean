# Derivative of the log-loss

For a Boolean label $y$ (write $\bar y = 1$ if $y$ is true and
$\bar y = 0$ otherwise), the log-loss $\ell_y(z) = \log(1 + e^{z}) - \bar y\, z$ is differentiable
at every $z \in \mathbb{R}$ with derivative $\ell_y'(z) = \sigma(z) - \bar y$, where
$\sigma(z) = 1/(1 + e^{-z})$ is the logistic function.
