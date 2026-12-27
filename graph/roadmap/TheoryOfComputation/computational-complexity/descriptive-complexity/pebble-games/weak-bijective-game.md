# Weak bijective $k$-pebble equivalence

Let $G,H$ be finite nonempty simple undirected graphs on $U,V$, and $k\ge 2$ an integer.
Player II loses immediately if $|U|\ne |V|$. A position is a set $p\subseteq U\times V$ of
at most $k-1$ pairs. Start with $p=\varnothing$ and repeat:

1. If $|p|=k-1$, player I marks a pair $e\in p$ for removal. Otherwise no pair is marked.
2. Player II chooses a bijection $f:U\to V$.
3. Player I chooses a pair $d=(u,f(u))$ from it.
4. Test $p\cup\{d\}$ **before** removing anything. If it is not an injective partial matching
   preserving both edges and nonedges, II loses. Otherwise take the next position to be
   $(p\setminus\{e\})\cup\{d\}$ if a pair was marked, and $p\cup\{d\}$ if not.

Write $G\equiv_C^{<k}H$ if II has a strategy to continue forever. For tuples $\bar u,\bar v$
of equal length $s<k$, write $(G,\bar u)\equiv_C^{<k}(H,\bar v)$ for the same condition starting
from $\{(u_i,v_i):1\le i\le s\}$. Repeated pairs count only once.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [The counting (bijective) $k$-pebble game](bijective-game.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.1.2, pp. 31–32, round steps 1–4 and Definition 5.12.
