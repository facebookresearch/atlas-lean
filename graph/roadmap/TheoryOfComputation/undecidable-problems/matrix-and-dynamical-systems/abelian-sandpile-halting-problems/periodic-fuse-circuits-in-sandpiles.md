# Periodic fuse circuits are realized by periodic-plus-finite sandpiles on ℤ³

A fuse circuit built from finitely many gates repeated along $\mathbb{Z}^3$ and started from finitely many wires can be laid out in the cubic lattice as a periodic configuration of chips with finitely many chips added, so that the sandpile path of a wire topples exactly when the wire is on in the final state of the circuit.

**Lemma.** Let $W_0$ be a finite set and let $(A, O)$ be a [fuse circuit](fuse-circuits.md) on the set of wires $W = \mathbb{Z}^3 \times W_0$ that is *periodic*: there are finitely many and gates and finitely many or gates on $W$, each with finitely many input wires and finitely many output wires, such that $A$ is the set of all translates of these and gates and $O$ the set of all translates of these or gates, where $u \in \mathbb{Z}^3$ translates a gate by replacing each of its input and output wires $(c, w)$ with $(c + u, w)$. Let $S_0 \subseteq W$ be finite and let $a \in W$. There are a [periodic-plus-finite sandpile](periodic-plus-finite-abelian-sandpiles-on-z3.md) on $\mathbb{Z}^3$, computable from $W_0$, the finitely many gates generating the circuit, $S_0$ and $a$, and pairwise disjoint nonempty finite sets $P_w \subseteq \mathbb{Z}^3$, one for each wire $w \in W$, with the origin in $P_a$, such that for every wire $w$: if $w$ is on in the final state of $(A, O)$ from the initial condition $S_0$, then every vertex of $P_w$ topples at least once in the sandpile process, and otherwise no vertex of $P_w$ topples.

## Depends on

- [Fuse circuits](fuse-circuits.md)
- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

- [Sandpile abelian property wanted](sandpile-abelian-property-wanted.md)

## Expansion

A good expansion adds and links pages for the wire, the diode, the and gate and the or gate as sandpile gadgets (Sections 2.2–2.3, pp. 8–11), for their non-interference when far apart (p. 9), and for laying out the gates of one period in a cube of $\mathbb{Z}^3$ (Section 2.5, p. 11; Section 3.2, pp. 15–18).

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2: Sections 2.2–2.3, pp. 8–11 (wires, diodes, wait gates and the logic gates built from them in a sandpile on $\mathbb{Z}^3$, credited there to Moore and Nilsson), Section 2.5, p. 11 (any arrangement of gates in three dimensions), Section 3.2, pp. 15–18 (the periodic layout in cubes and the chips added to start the circuit), and the proof of Theorem 2, p. 18 (the translation putting a wire through the origin).
- C. Moore and M. Nilsson, "The computational complexity of sandpiles", *Journal of Statistical Physics* 96 (1999), 205–224, for the gadgets, as cited in the paper above (not read; unverified).
