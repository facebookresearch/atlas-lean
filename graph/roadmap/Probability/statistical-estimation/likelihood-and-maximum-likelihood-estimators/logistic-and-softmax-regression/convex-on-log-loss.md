# Convexity of the log-loss

For a Boolean label $y$, write $\bar y = 1$ if $y$ is true and
$\bar y = 0$ otherwise. The log-loss of the score $z \in \mathbb{R}$ on $y$,
$\ell_y(z) = \log(1 + e^{z}) - \bar y\, z$, is a convex function of $z$ on $\mathbb{R}$.
