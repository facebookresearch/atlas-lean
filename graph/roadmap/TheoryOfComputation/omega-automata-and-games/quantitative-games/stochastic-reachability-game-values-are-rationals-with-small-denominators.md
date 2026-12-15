# Values of stochastic reachability games are rationals with small denominators

Let $\mathcal{G}$ be a [stochastic reachability game](stochastic-arenas-and-games.md) whose transition probabilities are rational numbers, let
$D$ be a common denominator of all of them, and let $K$ be the number of *significant* random vertices, the random vertices $u$ with
$\delta(u)(v) > 0$ for at least two different vertices $v$. Then the values of $\mathcal{G}$ are rational numbers whose lowest common
denominator is at most $D^K$: there is a natural number $M \le D^K$ such that every value is $\mathrm{val}^{\mathcal{G}}(u) = a_u / M$ for some
$a_u \in \mathbb{N}$. The bound $D^K$ can be replaced by $\prod_u d_u \le D^K$, where $u$ ranges over the random vertices and $d_u$ is the
lowest common denominator of the transition probabilities at $u$.

## Depends on

- [Stochastic arenas, stochastic reachability games and simple stochastic games](stochastic-arenas-and-games.md)

## Proof depends on

- [Stochastic reachability games are positionally determined](stochastic-reachability-games-are-positionally-determined.md)

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of the version arXiv:2305.10546v2, 2025), Chapter 7 (N. Bertrand, P. Bouyer, N. Fijalkow and M. Skomra, "Stochastic games"): Section 7.2.3, Lemma 7.6 (absorption probabilities of a Markov chain with rational transition probabilities), Corollary 7.1 with its proof, and Remark 7.2 (the bound $\prod_u d_u$).
