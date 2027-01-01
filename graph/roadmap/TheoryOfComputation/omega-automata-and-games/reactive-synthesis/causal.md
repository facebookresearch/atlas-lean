# Causal

An implementation $f$ is causal when the $k$-th output letter depends only on the first $k$
input letters, the current one included: if two input words $u$ and $v$ agree at positions
$1, \dots, k$, then $f(u)$ and $f(v)$ agree at position $k$.
