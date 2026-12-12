# Law of a Lévy process started at $x$

For a measure $P$ on a measurable space $\Omega$, a family $X = (X_t)_{t \ge 0}$ of real
functions on $\Omega$, and $x \in \mathbb{R}$, this is the pushforward of $P$ along the path map
$\omega \mapsto (t \mapsto x + X_t(\omega))$, a measure on path space
$\mathbb{R}_{\ge 0} \to \mathbb{R}$. When $P$ is a probability measure and every $X_t$ is
measurable, it is the law $P_x$ of the shifted process $x + X$ under $P$, and expectation $E_x$
is integration against it. As for Mathlib's `Measure.map`, if the path map is not almost
everywhere measurable it is instead the zero measure when $P = 0$ and otherwise the Dirac mass at
an unspecified path.
