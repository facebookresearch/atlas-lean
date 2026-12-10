# Cross-entropy is invariant under shifting the scores

Let $C$ be a nonempty finite set of
classes, $y \in C$, and $\ell_y(z) = \log \sum_{i \in C} e^{z_i} - z_y$ the cross-entropy of class
scores $z \in \mathbb{R}^C$ on $y$. For every $z \in \mathbb{R}^C$ and $c \in \mathbb{R}$,
$\ell_y(z + c) = \ell_y(z)$, where $(z + c)_i = z_i + c$.
