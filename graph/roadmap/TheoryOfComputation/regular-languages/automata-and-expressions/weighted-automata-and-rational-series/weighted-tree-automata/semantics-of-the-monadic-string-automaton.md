# Semantics of the monadic encoding of a weighted string automaton

Let $\Gamma$ be a finite nonempty alphabet and let $\Sigma_\Gamma$ have one nullary symbol $e$ and
one unary symbol for each letter of $\Gamma$. There exists a bijection
$u:\Gamma^*\to T_{\Sigma_\Gamma}$ from words to ground trees, with $u(\varepsilon)=e$, that
preserves both semantics in the following sense. For every strong bimonoid $B$ and every weighted
string automaton $A$ over $\Gamma$ and $B$, let $A_t$ be its corresponding monadic tree automaton.
Then for every word $w\in\Gamma^*$,

$$
[\![A]\!]^{\mathrm{init}}(w)=[\![A_t]\!]^{\mathrm{init}}(u(w)),\qquad
[\![A]\!]^{\mathrm{run}}(w)=[\![A_t]\!]^{\mathrm{run}}(u(w)).
$$

The superscripts denote initial algebra and run semantics, respectively. The same two equations
hold when one starts with a monadic tree automaton and takes its corresponding string automaton.

## Depends on

- [Weighted string automata as monadic tree automata](weighted-string-automata-as-monadic-tree-automata.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8.5, p. 40 (the two semantics equations).
