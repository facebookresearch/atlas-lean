# Mertens-Zamir limit value with lack of information on both sides

When each player privately knows an independent component of the state, the values of long finitely repeated zero-sum games converge to the unique solution of a pair of functional equations mixing concavification in one prior and convexification in the other.

**Setting.** A [repeated game with incomplete information](repeated-game-incomplete-information.md) with lack of information on both sides: $K=L\times M$ finite, independent prior $(p,q)\in\Delta(L)\times\Delta(M)$, player 1 told $\ell$, player 2 told $m$, actions observed, $n$-stage values $v_n(p,q)$ and non-revealing value $u(p,q)$. For $f$ on $\Delta(L)\times\Delta(M)$, $\operatorname{cav}_pf$ is the least function concave in $p$ for each fixed $q$ dominating $f$, and $\operatorname{vex}_qf$ the greatest function convex in $q$ for each fixed $p$ dominated by $f$.

**Theorem (Mertens-Zamir 1971).** The limit $v=\lim_{n\to\infty}v_n$ exists uniformly on $\Delta(L)\times\Delta(M)$, and $v$ is the unique continuous solution of

$$
v=\operatorname{vex}_q\max\{u,v\},\qquad v=\operatorname{cav}_p\min\{u,v\}.
$$

**Remark.** The infinitely repeated game need not have a uniform value: its maxmin $\operatorname{cav}_p\operatorname{vex}_qu$ and minmax $\operatorname{vex}_q\operatorname{cav}_pu$ may differ, and $v$ lies between them.

## Depends on

- [Repeated game with incomplete information](repeated-game-incomplete-information.md)

## Proof depends on

- [Aumann-Maschler cav u theorem](aumann-maschler-cav-u.md)

## Expansion

- The functions $v_n$ are concave in $p$, convex in $q$ and uniformly Lipschitz, so limit points exist by Arzela-Ascoli.
- Each player, using splitting at the current posterior and optimal non-revealing play, shows every limit point $w$ satisfies $w\le\operatorname{cav}_p\min\{u,w\}$ and $w\ge\operatorname{vex}_q\max\{u,w\}$.
- A maximum-principle argument shows the system has at most one continuous solution, so all limit points coincide.

## Sources

- Mertens, J.-F., and Zamir, S. (1971). The value of two-person zero-sum repeated games with lack of information on both sides. International Journal of Game Theory 1, 39-64. [doi:10.1007/bf01753433](https://doi.org/10.1007/bf01753433)
