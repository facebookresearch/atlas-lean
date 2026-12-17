# Every interacting-tunnel reversible deterministic gadget simulates the locking 2-toggle

Copies of any reversible deterministic gadget with interacting tunnels can be wired into a system that behaves like a locking
2-toggle.

**Theorem.** Let $G$ be a $k$-tunnel gadget, in the sense of [gadgets and motion-planning games](gadgets-and-motion-planning-games.md),
that is reversible, deterministic and has interacting tunnels. Then $G$ simulates the locking 2-toggle: some system of
copies of $G$ has two lines, each joining two of its locations, such that at the start one line can be traversed in one
direction and the other line in the opposite direction, neither in the other direction, and after a traversal of either line
the only possible traversal is back across the same line. The system can be chosen so that traversing a line always takes
exactly six traversals of copies of $G$.

## Depends on

- [Gadgets and motion-planning games](gadgets-and-motion-planning-games.md)

## Proof depends on

None.

## Expansion

- Prove that $G$ has states $1$ and $2$ and two different tunnels such that traversing the first tunnel in one direction
  takes state $1$ to state $2$, and in the other direction state $2$ to state $1$, while the second tunnel cannot be traversed
  in a fixed direction in state $1$ and can be in state $2$ (Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3,
  p. 62:8).
- Prove that copies of $G$ can be combined into a one-directional edge, a tunnel that, in a suitable state, admits a traversal in
  one direction and none in the other (Demaine, Hendrickson and Lynch, 2020, §2.1, Lemma 4 and its proof, p. 62:8).
- Prove that copies of $G$ can be combined into a 1-toggle, a tunnel that can be traversed in one direction only and whose
  traversal reverses the direction in which it can be traversed (Demaine, Hendrickson and Lynch, 2020, §2.1, Lemma 4, p. 62:8, and Lemma 5 and its
  proof, pp. 62:8–62:9).
- Prove that the system made in series of a copy of $G$ in state $2$, a pair of oppositely directed 1-toggles and a copy of
  $G$ turned end for end, also in state $2$, can be traversed at the start exactly along the line through the first tunnels in
  one direction and along the line through the second tunnels in the other, and that after a traversal of the first line the
  only possible traversal is back across the same line (Demaine, Hendrickson and Lynch, 2020, §2.1, Lemma 5, pp. 62:8–62:9, and the proof of Theorem 3, p. 62:9).
- Prove that after a traversal of the line through the second tunnels of that system the only possible traversal is back
  across the same line (stated without proof in Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3, p. 62:9).
- Prove that traversing a line of that system takes four traversals of copies of $G$ when $G$ has a one-directional tunnel
  and six otherwise (stated without proof in Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3,
  p. 62:9).
- Prove that further gadgets, for example another pair of 1-toggles, can be included so that traversing a line always takes
  exactly six traversals of copies of $G$ (stated without proof in Demaine, Hendrickson and Lynch, 2020, §2.1, proof of Theorem 3, p. 62:9).

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62), read in this LIPIcs version, whose numbering and page numbers are used here: §2.1, Theorem 3 and its proof, with Lemmas 4 and 5, pp. 62:7–62:9. The source does not define simulation; the statement describes the locking 2-toggle behaviour that the source checks for its construction on p. 62:9.
