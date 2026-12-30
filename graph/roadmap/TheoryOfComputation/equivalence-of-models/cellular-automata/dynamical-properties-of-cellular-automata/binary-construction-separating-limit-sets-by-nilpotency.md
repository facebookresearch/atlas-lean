# A binary construction keeps the limit sets of two automata when a spreading automaton is nilpotent and makes them equal otherwise

This node covers the construction on which the undecidability of [nontrivial properties of limit sets of binary cellular automata](nontrivial-properties-of-limit-sets-of-binary-cellular-automata-are-undecidable.md) rests.

**Statement.** Let $G_0$ and $G_1$ be nonsurjective cellular automata on $\{0, 1\}$ with a common quiescent state, and let $N$ be a one-dimensional cellular automaton having a spreading state $\theta$, that is, a state that the local rule of $N$ produces whenever it occurs in its argument. Cellular automata are the one-dimensional automata of [cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md), with nilpotency as defined there; a state $q$ is quiescent for an automaton if its local rule maps the word $q \cdots q$ to $q$, and the limit set of an automaton $F$ on $B^{\mathbb Z}$ is $\Omega_F = \bigcap_{j \in \mathbb N} F^j(B^{\mathbb Z})$. There is a single algorithm that, given the local rules of any such $G_0$, $G_1$ and $N$, computes two cellular automata $F_0$ and $F_1$ on $\{0, 1\}$ such that:

- if $N$ is nilpotent, then $\Omega_{F_0} = \Omega_{G_0}$ and $\Omega_{F_1} = \Omega_{G_1}$;
- if $N$ is not nilpotent, then $\Omega_{F_0} = \Omega_{F_1}$.

## Expansion

A good expansion adds, from a settling source, pages for what the proof of Lemma 4.2 uses directly:

- a forbidden word of the image of a nonsurjective automaton, computable from its local rule (pp. 2–3);
- partial cellular automata, the restriction of an automaton to a subshift of finite type, and the limit set of such a restriction (pp. 3 and 9);
- the Firing Squad automaton, which the source takes from Kari's 1994 paper proving the Rice theorem for limit sets (Proposition 2.1, p. 4);
- the binary simulation automaton of Section 3 and the set $\Lambda$ of partially encoding configurations (pp. 5–7);
- the limit set of that automaton: Lemma 3.5 (p. 7), Lemma 3.6 for a nilpotent $N$ and Lemma 3.7 for a non-nilpotent $N$ (p. 8);
- the automata $F_0$ and $F_1$ of the proof of Lemma 4.2 (p. 9).

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)

## Proof depends on

None.

## Sources

- P. Guillon and G. Richard, *Revisiting the Rice theorem of cellular automata*, STACS 2010, LIPIcs 5, pp. 441–452, [doi:10.4230/LIPIcs.STACS.2010.2474](https://doi.org/10.4230/LIPIcs.STACS.2010.2474) (not read; unverified); read in [arXiv:1001.0253v4](https://arxiv.org/abs/1001.0253v4), whose numbering and pages are used: Lemma 4.2 with its proof, and the proof of Theorem 4.3, which builds $F_0$ and $F_1$ algorithmically (p. 9); the remark on computable forbidden words of images (p. 2); Definitions 1.2 and 1.3, partial cellular automata and spreading states (p. 3); Proposition 2.1 (p. 4); the binary simulation automaton and Lemmas 3.5–3.7 (pp. 5–8).
