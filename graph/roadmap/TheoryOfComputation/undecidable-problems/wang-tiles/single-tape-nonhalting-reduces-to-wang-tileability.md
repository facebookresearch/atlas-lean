# Single-tape nonhalting reduces to Wang tileability

Choose a finite tape alphabet $\Gamma$ with a blank symbol and primitive recursive coding, a finite state type $\Lambda$
with a start state, a deterministic single-tape machine $M$, and a finite transition-closed state set witnessing
[the undecidability of single-tape halting](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md).
Inputs are words $w : \operatorname{List}(\Gamma)$. Encode a finite Wang tile set by a finite list of quadruples of
natural-number colors $(t_N,t_E,t_S,t_W)$, with duplicate entries ignored. The predicate that $M$ does not halt on
$w$ is many-one reducible to the predicate that the encoded tile set admits a valid tiling of the plane: a multi-stack
machine computes from the code of $w$ the code of a tile set $T_w$ such that $T_w$ tiles the plane if and only if
$M$ does not halt on $w$.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Halting of a single-tape machine](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Compactness criterion for Wang tilings](exists-valid-iff-squares.md)

## Expansion

A complete expansion gives separate planned pages for:

- the macro-tile simulation and fixed-point self-simulating tile set of Durand, Romashchenko and Shen, Sections 2.1–2.3;
- their variable-zoom hierarchy whose computation time grows with the level, Section 5;
- the computable transformation that writes $w$ on a blank tape and embeds the resulting parallel computation in the hierarchy;
- both directions of $T_w$ tiles the plane if and only if $M$ does not halt on $w$, including the finite-square compactness step;
- a multi-stack machine computing the code map $w \mapsto T_w$ for the encodings fixed above.

## Remarks

Durand, Romashchenko and Shen write that, to reduce a halting instance to the domino problem, one adds to the program
embedded in their variable-zoom construction "the parallel computation of $M$ on the empty tape; if it terminates,
this destroys the tiling." Linz's blank-tape transformation supplies the program that first writes $w$ and then
simulates the fixed machine $M$.

## Sources

- B. Durand, A. Romashchenko and A. Shen, "Fixed-point tile sets and their applications", *Journal of Computer and
  System Sciences* 78(3):731–764, 2012, doi:10.1016/j.jcss.2011.11.001; openly readable full text
  [arXiv:0910.2415v7](https://arxiv.org/pdf/0910.2415v7), read 2026-12-12: Sections 2.1–2.3, pp. 5–9, and Section 5,
  pp. 14–15.
- P. Linz, *An Introduction to Formal Languages and Automata*, 6th ed., Jones & Bartlett Learning, 2017,
  Chapter 12, "The Blank-Tape Halting Problem" and Figure 12.3; the publisher's companion
  [Chapter 12 slides](https://www.cs.csustan.edu/~mmartin/teaching/CS4410F18/Linz_CH12.pdf), dated 2018-11-26
  and read 2026-12-12, give the construction that writes $w$ before simulating $M$.
