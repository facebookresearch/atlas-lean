# Affine Assignment

For integers $n, s \ge 0$, let $m$ be the number of binary digits of $n - 1$ (with $m = 0$ when $n \le 1$). The affine assignment with seed $s$ is the list of $n$ bits whose $i$-th entry, for $0 \le i < n$, is $s_0 \oplus \bigoplus_{j < m} (s_{j+1} \wedge i_j)$, where $s_j$ and $i_j$ denote the $j$-th binary digits of $s$ and $i$.
