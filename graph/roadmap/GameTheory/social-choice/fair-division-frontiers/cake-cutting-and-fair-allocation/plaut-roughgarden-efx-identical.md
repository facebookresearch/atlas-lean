# Plaut-Roughgarden EFX for identical valuations

When all agents share one monotone valuation over indivisible goods, an allocation that is envy-free up to any good always exists; maximizing the leximin++ order produces one.

**Setting.** A finite set $G$ of indivisible goods and $n\ge 1$ agents with a common valuation $v:2^G\to\mathbb{R}_{\ge 0}$, monotone ($S\subseteq S'$ implies $v(S)\le v(S')$) with $v(\varnothing)=0$. An allocation is an ordered partition $X=(X_1,\dots,X_n)$ of $G$. It is EFX if for all $i\ne j$ and every $g\in X_j$, including goods with zero marginal value in $X_j$,

$$
v(X_i)\ge v(X_j\setminus\{g\}).
$$

**Theorem (Plaut and Roughgarden 2020).** With identical monotone valuations an EFX allocation exists. Order allocations by leximin++: compare the smallest bundle value, then the size of a smallest-value bundle, then the second smallest value and its size, and so on, lexicographically. Every leximin++ maximal allocation is EFX.

**Conventions.** When $v$ is strictly monotone the marginal-value proviso is vacuous; all goods must be allocated.

## Expansion

- Leximin++ maxima exist because there are finitely many allocations.
- If $v(X_i)<v(X_j\setminus\{g\})$, a minimum-value agent $k$, chosen with the smallest bundle among those, also has $v(X_k)<v(X_j\setminus\{g\})$, and $k\ne j$.
- Moving $g$ from $X_j$ to $X_k$ keeps bundle $k$'s value at least $v(X_k)$ while enlarging it, keeps bundle $j$ above $v(X_k)$ and leaves the rest unchanged; the result is strictly larger in leximin++, a contradiction.

## Depends on

None.

## Proof depends on

None.

## Sources

- Original paper: B. Plaut, T. Roughgarden, Almost envy-freeness with general valuations, SIAM Journal on Discrete Mathematics 34(2) (2020).
- Author's version of the same paper: [Almost envy-freeness with general valuations (PDF)](https://timroughgarden.org/papers/efx.pdf).
