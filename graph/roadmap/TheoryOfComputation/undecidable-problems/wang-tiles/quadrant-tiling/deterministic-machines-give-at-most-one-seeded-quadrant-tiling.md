# A deterministic machine gives at most one tiling of the quadrant with an origin tile

Let $M$ be a Turing machine that respects the end marker and is deterministic: for every state $q$ and symbol $a$ it has at most one transition $(q,a)\to(r,b,d)$. Let $w$ be a word over the tape alphabet without the end marker, and let $\mathbb T_w$ be the tile system computed from $M$ and $w$ by [the encoding of the infinite runs from a given word](seeded-quadrant-tilings-encode-runs-from-a-word.md). Then there is at most one homomorphism from the quadrant $\Gamma$ to $\mathbb T_w$, and there is one exactly when $M$ runs forever from $w$, that is, when its computation from the initial configuration on $w$ never reaches a configuration without an applicable transition.

## Depends on

- [Tilings of the quadrant with an origin tile encode the infinite runs from a given word](seeded-quadrant-tilings-encode-runs-from-a-word.md)

## Proof depends on

- [Tilings of the quadrant with an origin tile encode the infinite runs from a given word](seeded-quadrant-tilings-encode-runs-from-a-word.md)

## Expansion

Compare the deterministic case with the reduction in the appendix cited below. No further steps need pages.

## Sources

- Alberto Larrauri, *Ineffectiveness for Search and Undecidability of PCSP Meta-Problems*, FOCS 2025, <https://doi.org/10.1109/FOCS63196.2025.00070>; in arXiv:2504.04639v4, Appendix A.1: background, for a reduction from Turing machines to tilings of the quadrant with an origin constraint.
- The statement on uniqueness and its proof are derived here.
