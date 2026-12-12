# The periodic tape circuit in a cubic sandpile

Consider a deterministic Turing machine with finite state set $Q$, start state $q_0$, final states $F\subseteq Q$, and finite tape alphabet $\Gamma$ with blank symbol $\beta$. Its tape squares are indexed by $x\in\mathbb Z$. In a nonfinal state it reads one symbol, writes a symbol, changes state and moves one square left or right. A square carrying $\gamma$ is in tape state $t(\gamma)$ if the head is elsewhere, or head state $h(q,\gamma)$ if the head is there in state $q$.

Cairns's periodic circuit repeats the same block of sandpile wires and gates in cubes of $\mathbb Z^3$. In the active layer, the cube $c(x,t)$ stores the state of tape square $x$ at **machine step** $t$. These are spatial coordinates, not a clock for sandpile topplings. The tape-update connections stay in one layer; the remaining dimension gives wires room to cross without touching.

Choose distinct binary codes of a common length for the tape and head states. Each cube has two state wires per bit, one for zero and one for one. The bit is undecided until a wire in its pair topples. For each triple of previous states containing at most one head and no final head, the cube has an AND gate. Its inputs are the wires encoding that triple in $c(x-1,t-1)$, $c(x,t-1)$ and $c(x+1,t-1)$. Its output is connected to the wires encoding the new center state prescribed by one machine transition.

Moore and Nilsson's wires and AND and OR gates can be built in sandpiles of dimension at least two. In three dimensions a wire is a path of vertices with five chips apiece. One added chip starts a toppling that travels along the wire. Diodes on the inputs of a wait-two or wait-one junction turn it into an AND or OR gate, respectively, so the output cannot set off an unused input.

## Depends on

- [Final-state halting for a write-and-move machine](write-and-move-machine-halting.md)
- [One-shot fuse circuits](one-shot-fuse-circuits.md)
- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

None.

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §§1.7, 2.2–2.3 and 2.5 (Moore–Nilsson wires, gates and crossings), §§3.1–3.2.2, Figure 9 and footnote 9 (machine, cube layout and state wires).
