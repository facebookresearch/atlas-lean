# The weighted word game

Let $F$ be the free group on a finite set of generators, with identity the empty word $\varepsilon$. A position is a pair $(u,k)\in F\times\mathbb Z$. Each player has a finite set of moves $(v,z)$, represented by a group word and an integer. The move sends $(u,k)$ to $(uv,k+z)$: append on the right and cancel adjacent inverse letters.

Starting from $(w,0)$ for a given word $w$, Defender and Attacker alternate, Defender first. Attacker wins by forcing a visit to $(\varepsilon,0)$ after at least one move, whatever Defender plays.

## Depends on

- [Winning an Attacker–Defender reachability game](attacker-defender-reachability.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

None.

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §§2 and 4.1, before Lemma 5; see also [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), §4.1.
