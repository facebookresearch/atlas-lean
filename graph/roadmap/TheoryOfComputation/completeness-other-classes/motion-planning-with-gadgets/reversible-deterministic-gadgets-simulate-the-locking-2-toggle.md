# Every interacting-tunnel reversible deterministic gadget simulates the locking 2-toggle

Copies of any reversible deterministic gadget with interacting tunnels can be wired into a system that behaves like a locking
2-toggle.

**Theorem.** Let $G$ be a $k$-tunnel gadget, in the sense of [gadgets and motion-planning games](gadgets-and-motion-planning-games.md),
that is reversible, deterministic and has interacting tunnels. Call a choice of state for each gadget of a system a
*configuration* of the system, and say that a system *simulates* a gadget $H$ when it has a designated location for each
location of $H$ and a designated configuration for each state of $H$ such that, from the configuration of each state, a single
robot can go from one designated location to another without reaching a third exactly when $H$ in that state allows the
corresponding traversal, and every such passage leaves the system in the configuration of the state that the traversal
produces. Then some system of copies of $G$ simulates the locking 2-toggle in such a way that a robot that enters the system
at a designated location and leaves it at that same location leaves it in the configuration it found, and the system can be
chosen so that each passage consists of at least six traversals of copies of $G$ and some passage consists of exactly six.

## Depends on

- [Gadgets and motion-planning games](gadgets-and-motion-planning-games.md)

## Proof depends on

None.

## Expansion

- Prove that $G$ has states $1$ and $2$ and two different tunnels such that traversing the first tunnel in one direction
  takes state $1$ to state $2$, and in the other direction state $2$ to state $1$, while the second tunnel cannot be traversed
  in a fixed direction in state $1$ and can be in state $2$ (Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3,
  p. 62:8).
- Prove that a system of copies of $G$ simulates a one-directional edge, a one-tunnel gadget with states $1$ and $2$ in which
  the tunnel can be traversed from state $1$ in one direction only, to state $2$, and back from state $2$ (Demaine, Hendrickson
  and Lynch, 2020, §2.1, Lemma 4 and its proof, p. 62:8).
- Prove that a system of copies of $G$ simulates the 1-toggle, the one-tunnel gadget with two states in each of which its
  tunnel can be traversed in one direction only, the two states allowing opposite directions and each traversal switching to
  the other state (Demaine, Hendrickson and Lynch, 2020, §2.1, Lemma 4, p. 62:8, and Lemma 5 and its proof, pp. 62:8–62:9).
- Prove that the system made in series of a copy of $G$ in state $2$, a pair of oppositely directed 1-toggles and a copy of
  $G$ turned end for end, also in state $2$, can be passed from the start exactly along the line through the first tunnels in
  one direction and the line through the second tunnels in the other, and that after the first of these passages the only possible passage is back along the
  same line (Demaine, Hendrickson and Lynch, 2020, §2.1, Lemma 5, pp. 62:8–62:9, and the proof of Theorem 3, p. 62:9).
- Prove that after the passage along the line through the second tunnels of that system the only possible passage is back
  along the same line (stated without proof in Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3, p. 62:9).
- Prove that each passage of that system can be made with four traversals of copies of $G$ when $G$ has a one-directional
  tunnel and with six otherwise (stated without proof in Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3,
  p. 62:9).
- Prove that adding a further pair of 1-toggles in series when $G$ has a one-directional tunnel keeps the system a
  simulation of the locking 2-toggle in which every passage takes at least six traversals of copies of $G$ and some take
  exactly six (stated without proof in Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3, p. 62:9).
- Prove that a robot that enters that system at a designated location and leaves it at the same location leaves it in the
  configuration it found (not covered in Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3, p. 62:9).

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62), read in this LIPIcs version, whose numbering and page numbers are used here: §2.1, Theorem 3 and its proof, with Lemmas 4 and 5, pp. 62:7–62:9. The source uses simulation without defining it; the definition in the statement above is this page's reading of its constructions.
