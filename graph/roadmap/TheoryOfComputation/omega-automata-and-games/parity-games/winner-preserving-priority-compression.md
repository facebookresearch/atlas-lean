# Winner-preserving compression of parity-game priorities

Let $G$ be a [parity game](parity-game.md) with finitely many positions, $n$ of them, in which every position has a move and player Even wins an infinite play when the largest priority occurring infinitely often is even. The *compression* of $G$ is the map $\omega$, defined on the priorities that occur in $G$, that is

- monotone: $p \le q$ implies $\omega(p) \le \omega(q)$;
- decreasing: $\omega(p) \le p$;
- parity-preserving: $\omega(p) \equiv p \pmod 2$;
- dense: if $\omega(p) < \omega(q) - 1$, then $\omega(p) < \omega(r) < \omega(q)$ for some priority $r$ occurring in $G$;
- minimal: its least value is $0$ or $1$.

Such a map exists and is unique. List the priorities occurring in $G$ in increasing order and group them into maximal runs of consecutive entries of the same parity; then $\omega$ sends every priority of the $k$-th run ($k = 0, 1, 2, \dots$) to $a + k$, where $a \in \{0, 1\}$ has the parity of the least priority of $G$. So $\omega$ merges consecutive occurring priorities of the same parity and closes the gaps between the others.

**Theorem.** Let $\mathrm{Comp}(G)$ be the game with the same positions, owners and moves as $G$ in which each position $v$ has priority $\omega(p(v))$, where $p(v)$ is its priority in $G$. Then $G$ and $\mathrm{Comp}(G)$ have the same [winning regions](winning-region.md) and the same [winning strategies](wins-from.md): the winner of a play depends only on the parities and the order of the priorities, and $\omega$ keeps the parity of every priority and never reverses the order of two priorities, so every play has the same winner in both games.

The priorities of $\mathrm{Comp}(G)$ are exactly $a, a + 1, \dots, d - 1$ for some $d$, each the priority of some position, so $d - a \le n$. If the least priority of $G$ is even, every value in $\{0, \dots, d - 1\}$ occurs and $d \le n$; if it is odd, every value in $\{1, \dots, d - 1\}$ occurs, $0$ does not, and $d \le n + 1$.

## Depends on

- [Parity game](parity-game.md)
- [Winning region of a parity game](winning-region.md)
- [Winning strategy from a position](wins-from.md)

## Proof depends on

None.

## Sources

- O. Friedmann and M. Lange, "Solving parity games in practice", *Automated Technology for Verification and Analysis (ATVA 2009)*, LNCS 5799, Springer, 2009, 182-196, <https://doi.org/10.1007/978-3-642-04761-9_15>, Section 2 (finite parity games with the max-parity condition) and Section 3.3 (priority compression: the defining properties, uniqueness, the single sweep starting with $0$ or $1$ according to the least priority, and the same winning regions and strategies).
- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, proof of Theorem 11 (removing an unused priority by lowering the larger priorities by two, under the min-parity condition).
