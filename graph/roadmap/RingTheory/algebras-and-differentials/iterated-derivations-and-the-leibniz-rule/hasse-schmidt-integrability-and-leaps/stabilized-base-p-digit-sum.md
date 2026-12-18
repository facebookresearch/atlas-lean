# The stabilized base-p digit sum

Let $p$ be prime and $n$ a positive integer. Write its base-$p$ expansion as $n=\sum_{r=0}^{s}e_rp^r$, with $s\ge 0$, $0\le e_r<p$ for $0\le r\le s$, and $e_s>0$. Define $s_p(n)=\sum_{r=0}^{s}e_r$. Starting with $n_0=n$, set $n_{j+1}=s_p(n_j)$ for every integer $j\ge 0$. The stabilized digit sum $T_p(n)$ is $n_j$ at the least $j\ge 0$ for which $n_j=n_{j+1}$. This index exists because a positive integer at least $p$ strictly decreases under $s_p$, whereas each integer from $1$ through $p-1$ is fixed.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. de la Paz Tirado Hernández, “Leaps of modules of integrable derivations in the sense of Hasse–Schmidt,” Journal of Pure and Applied Algebra 224 (2020), article 106209, arXiv:1901.03580v1, §2, Definitions 2.4, 2.6, and 2.8, Remark 2.5, and Lemma 2.7, pp. 13–14.
