# Second-order expansion of absorption probabilities in a parameter

Let $t \mapsto P_t$ be
a family of real matrices indexed by a finite state space $X$, $B$ a set of states, $z \in B$ and
$t_0 \in \mathbb{R}$, such that for every $t$ near $t_0$ the matrix $P_t$ is stochastic, every
$b \in B$ is absorbing ($P_t(b, b) = 1$), and every state $x \notin B$ reaches $B$
($P_t^n(x, b) > 0$ for some $n \in \mathbb{N}$ and $b \in B$). Let
$h_t(x) = \lim_{n \to \infty} P_t^n(x, z)$, and suppose that every entry has the expansion
$P_t(x, y) = P_{t_0}(x, y) + (t - t_0) P'(x, y) + O((t - t_0)^2)$ as $t \to t_0$. Let
$h' : X \to \mathbb{R}$ vanish on $B$ and satisfy
$h'(x) = \sum_y P'(x, y) h_{t_0}(y) + \sum_y P_{t_0}(x, y) h'(y)$ for every $x \notin B$. Then
$h_t(x) = h_{t_0}(x) + (t - t_0) h'(x) + O((t - t_0)^2)$ as $t \to t_0$, for every state $x$.

## Sources

- derived here.
