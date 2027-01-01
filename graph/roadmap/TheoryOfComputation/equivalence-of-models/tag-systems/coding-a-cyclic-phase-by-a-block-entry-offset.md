# Coding a cyclic phase by a block entry offset

Fix a cyclic tag system with $m\ge2$ appendants, initial phase zero and a marked index $0<h<m$. Let $\beta=md$ with $d\ge1$. Choose binary words $B_Y,B_N$ over $\{b,c\}$ of lengths at least $\beta$, both congruent to $-d$ modulo $\beta$. Encode a tape $w=w_0\cdots w_{k-1}$ as the concatenation $P=B_{w_0}\cdots B_{w_{k-1}}$.

Run the tag system with deletion number $\beta$ and rules $b\to b$, $c\to ub$ for a fixed nonempty binary word $u$, from $P R$ with $|R|\ge\beta-1$. While reading the encoded prefix, the first read in block $j$ has local offset

$$
(j\bmod m)d.
$$

Subsequent reads there occur at increments of $\beta$ up to the end of that block. If $B_N$ has $b$ at all offsets $0,d,\ldots,(m-1)d$ and $B_Y$ has $c$ at $hd$ and $b$ at the other listed offsets, then the first read of block $j$ selects $ub$ rather than $b$ exactly when the cyclic system uses the marked appendant at step $j$, for $0\le j<k$ with steps numbered from zero.

This describes the first pass over the initial tape only. It does not assert that the words appended in this pass encode the next tape.

## Depends on

- [Cyclic tag systems](cyclic-tag-systems.md) advance the phase on either symbol and use the current appendant only on $Y$.
- [Tag systems](tag-systems-and-cyclic-tag-systems.md) select the appendant by the first letter.

## Proof depends on

- [Reading a prefix in deletion-sized steps](reading-a-prefix-in-deletion-sized-steps.md)
- [Phase after successful steps](phase-of-run.md) for the cyclic system.
- Appending only at the end leaves the initial tape letters first in their original order until they are deleted.

## Expansion

Check the source for its specific block lengths and phase convention. Distinguish the first read in each block from later reads. The padding suffix here ensures successful deletions; it is not a claim about the initial word in the reduction.

## Sources

- T. Neary, *Undecidability in binary tag systems and the Post correspondence problem for five pairs of words*, DOI 10.4230/LIPIcs.STACS.2015.649, for the binary simulation problem. The block calculation is derived here.
