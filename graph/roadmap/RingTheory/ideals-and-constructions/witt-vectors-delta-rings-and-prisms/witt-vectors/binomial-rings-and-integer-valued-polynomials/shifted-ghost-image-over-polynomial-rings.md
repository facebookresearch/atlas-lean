# Shifted big Witt ghosts lift over the universal polynomial ring

Let $S$ be a divisor-closed subset of the positive integers, possibly empty, and let $n$ be a positive integer. Put $T=\{d\ge 1:nd\in S\}$, which is divisor-closed. Let $R=\mathbb Z[X_m\mid m\in S]$ be the polynomial ring in indeterminates indexed by $S$, and let $x=(X_m)_{m\in S}\in W_S(R)$. The family $(w_{nd}(x))_{d\in T}$ belongs to the image of the ghost map $W_T(R)\to R^T$.

## Depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)

## Proof depends on

- [Dwork congruences characterize big Witt ghost sequences](dwork-criterion-for-big-witt-ghosts.md)

## Proof outline

For each prime $p\in S$, let $\varphi_p$ be the integer-algebra endomorphism of $R$ sending $X_m$ to $X_m^p$ for every $m\in S$. It lifts the $p$th-power Frobenius on $R/pR$. Write $y_d=w_{nd}(x)$ for $d\in T$. For a prime $p$ dividing $d\in T$, apply Dwork's criterion on $S$ at the index $nd$. Using $v_p$ for the $p$-adic valuation of a positive integer, this gives

$$
y_d=w_{nd}(x)\equiv\varphi_p(w_{nd/p}(x))=\varphi_p(y_{d/p})\pmod{p^{v_p(nd)}R}.
$$

Since $v_p(nd)=v_p(n)+v_p(d)\ge v_p(d)$, this implies the required congruence modulo $p^{v_p(d)}R$. Every prime in $T$ also belongs to $S$, so the same lifts are available on $T$. Dwork's criterion on $T$ now gives the desired ghost preimage. If $T$ is empty, the congruences are vacuous and the empty family is the ghost of the empty Witt vector.

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), 135–207, [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), §1, Lemma 1.1 on p. 6 and its application to the free ring in the proof of Lemma 1.4 on p. 8 of the linked version.
