# Discounting functions for LTL

A *discounting function* assigns a real weight $\eta(n) \in [0,1]$ to each delay
$n \in \mathbb{N}$, starting at $0$. The weights satisfy $\eta(m) > \eta(n)$
whenever $m < n$, and $\lim_{n \to \infty} \eta(n) = 0$. The initial weight
$\eta(0)$ need not be $1$.
