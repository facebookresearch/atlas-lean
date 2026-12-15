# Approximation lemma comparing Ext over A(n) and A(r)

Let $p$ be a prime, with $p \ge 2$ including $p = 2$ and excluding $0$, $1$ and composite integers. Let $n \ge 0$ and $r \ge n$ be integers, including $r = n$ and $n = 0$. Let $f_n(s)$ be a nondecreasing function defined for $s \ge 0$, including $s = 0$. For $s_1 \le s_2$, $f_n(s_1) \le f_n(s_2)$. Let $N$ be an $A(r)_*$-comodule as in Ravenel, Chapter 3, Section 3.4, with $q$ as in Ravenel, Chapter 3, Section 3.4. Suppose that for every $s \ge 0$ and $t \in \mathbb{Z}$, including $s = 0$, $t = 0$ and negative $t$, the [comodule Ext group](classical-adams-spectral-sequence.md) $\operatorname{Ext}^{s,t}_{A(n)_*}(\mathbb{Z}/(p), N) = 0$ whenever $t - s < f_n(s)$. Then for $s \ge 1$ and $t - s < p^n q + f_n(s - 1)$, $\operatorname{Ext}^{s,t}_{A(n)_*}(\mathbb{Z}/(p), N) \cong \operatorname{Ext}^{s,t}_{A(r)_*}(\mathbb{Z}/(p), N)$, and for $s \ge 0$ and $t - s = p^n q + f_n(s)$, the map from the former to the latter is onto. If no such $f_n$ exists, the implication holds vacuously.

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 3, Section 3.4, Approximation Lemma 3.4.9, p. 89.
