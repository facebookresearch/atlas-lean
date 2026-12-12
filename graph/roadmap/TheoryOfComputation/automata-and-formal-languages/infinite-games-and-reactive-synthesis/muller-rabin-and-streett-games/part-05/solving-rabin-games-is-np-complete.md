# Solving Rabin games is NP-complete

Deciding whether Eve wins a given finite game with a [Rabin objective](../part-02/muller-rabin-and-streett-objectives.md), given by its
arena, coloring and pairs, from a given vertex is NP-complete. A certificate is a positional winning strategy, which exists
by positional determinacy and can be checked in polynomial time; hardness is by a reduction from satisfiability of
formulas in conjunctive normal form.

## Depends on

- [Muller, Rabin and Streett objectives](../part-02/muller-rabin-and-streett-objectives.md)

## Proof depends on

- [Rabin games are positionally determined for the Rabin player](../part-04/rabin-games-are-positionally-determined.md)

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of the version arXiv:2305.10546v2, 2025), Chapter 3 (N. Fijalkow and F. Horn, "Regular games"): Theorem 3.3 and its proof.
