# Semantics of the monadic encoding of a weighted string automaton

Let $A$ be a weighted string automaton over a finite nonempty alphabet $\Gamma$ and a strong
bimonoid $B$, and let $A_t$ be the corresponding tree automaton over the monadic ranked alphabet
$\Sigma_\Gamma$. For every $w\in\Gamma^*$, the initial algebra semantics of $A$ on $w$ equals that
of $A_t$ on $\operatorname{tree}(w)$, and the run semantics of $A$ on $w$ equals that of $A_t$ on
$\operatorname{tree}(w)$. The same equations hold when one starts with a monadic tree automaton and
takes its corresponding string automaton.

## Depends on

- [Weighted string automata as monadic tree automata](weighted-string-automata-as-monadic-tree-automata.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8.5, p. 40 (the two semantics equations).
