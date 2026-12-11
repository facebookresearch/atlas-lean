# Two-class cross-entropy is the log-loss

For a Boolean label $y$ (write $\bar y = 1$ if $y$
is true and $\bar y = 0$ otherwise) and $z \in \mathbb{R}$, the cross-entropy on $y$ of the scores
$0$ for false and $z$ for true is the log-loss of $z$:

$$\log(e^{0} + e^{z}) - s_y = \log(1 + e^{z}) - \bar y\, z,$$

where $s_y = z$ if $y$ is true and $s_y = 0$ otherwise.
