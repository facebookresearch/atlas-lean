# Logistic regression is the Bernoulli GLM

For data $(X_k, Y_k)_{k < m}$ with features
$X_k \in \mathbb{R}^\iota$, for a finite index set $\iota$, and Boolean labels $Y_k$, write
$y_k = 1$ if $Y_k$ is true and $y_k = 0$ otherwise. For every weight vector
$w \in \mathbb{R}^\iota$, the empirical risk of logistic regression,
$R(w) = \sum_{k < m} \bigl(\log(1 + e^{w \cdot X_k}) - y_k\, w \cdot X_k\bigr)$, equals the loss
$L_A(w) = \sum_{k < m} \bigl(A(w \cdot X_k) - y_k\, w \cdot X_k\bigr)$ of the canonical generalized
linear model with cumulant function $A(z) = \log(1 + e^{z})$, features $X_k$ and responses $y_k$.
