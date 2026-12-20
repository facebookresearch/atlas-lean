# The braid game

In the braid group $B_n$ on $n$ strands, an instance consists of an initial braid $b$ and two finite sets of braid words in the Artin generators $\sigma_1,\ldots,\sigma_{n-1}$ and their inverses. In each round Defender first appends one of its braids on the right; Attacker then appends one of its own. Composition joins the ends of the first braid to the starts of the second.

Attacker wins by forcing the identity braid to occur after at least one move. Equality here means isotopy fixing the two boundary planes pointwise: the resulting braid need not be written as the empty word. If $b$ is the identity, Attacker must return to it.

## Depends on

- [Winning an Attacker–Defender reachability game](attacker-defender-reachability.md)
- [Braid group on n strands](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/endomorphisms-of-braid-groups/braid-group.md)

## Proof depends on

None.

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §2, “Games,” and §4.4, Definition 1 and the braid game before Theorem 14; see also [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), §4.3, Definition 9 and the braid game.
