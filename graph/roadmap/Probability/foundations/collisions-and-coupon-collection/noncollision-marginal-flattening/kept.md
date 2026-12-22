# First label after rejecting a repeated pair

For every real-valued function $p$ on a
finite set of labels, `kept p i` is $p_i(1-p_i)/(1-\sum_j p_j^2)$; it is $0$ when $1-\sum_j
p_j^2 = 0$ (by `div_zero`). If $p_i \ge 0$ for every $i$, $\sum_i p_i = 1$ and $1-\sum_j p_j^2 >
0$, then `kept p i` equals $\bigl(\sum_{j \ne i} p_i p_j\bigr)/(1-\sum_j p_j^2)$ and these
values sum to $1$ over $i$ (by `flatten`).

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.2, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, entropy measures, pp. 171–173. Vadhan defines the collision probability of independent copies. This conditional one-label law is considered here.
