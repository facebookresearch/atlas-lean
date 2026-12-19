# The word game on pairs of free-group words

Let $F$ be free on two generators, and let $G$ be free on one or two generators. Write $\varepsilon$ for the identity in each group. Positions are pairs in $F\times G$. Defender has a finite set of moves $(v,\varepsilon)$ and Attacker a finite set of moves $(u,u')$. A move multiplies the current pair on the right, with free reduction performed separately in each component.

For an input $w\in F$, the initial pair is $(w,\varepsilon)$ and the target is $(\varepsilon,\varepsilon)$. In each round Defender chooses first, then Attacker replies. Attacker must force the target after a positive number of moves; for $w=\varepsilon$ this asks for a return.

## Depends on

- [Winning an Attacker–Defender reachability game](attacker-defender-reachability.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

None.

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.2, before Theorem 9 (binary alphabets and the unary weight encoding); see also [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), §4.2.
