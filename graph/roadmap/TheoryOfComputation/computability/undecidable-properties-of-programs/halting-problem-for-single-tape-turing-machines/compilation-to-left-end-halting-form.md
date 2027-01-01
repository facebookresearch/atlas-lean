# Compilation to left-end halting form

Consider a deterministic [single-tape Turing machine](tm0-halts-on.md) $M$ with finitely many
states and tape symbols, a start state and a blank symbol. Its tape is indexed by the integers.
It starts at cell $0$ on an entirely blank tape. Each instruction specifies a next state and
either writes a symbol or moves one cell left or right. A missing instruction halts the run.

There is a computable map on finite transition tables sending every such $M$ to a
[left-end halting machine](../../../undecidable-problems/extended-finite-automata/emptiness-of-realtime-alternating-automata/left-end-halting-turing-machines.md)
$C(M)$. The run of $C(M)$ starting on the left-end symbol with all other cells blank halts
if and only if the blank-tape run of $M$ halts.

More precisely, if $M$ halts after $n\ge 0$ instructions with head at $z\in\mathbb Z$, then
$C(M)$ first returns to its left-end symbol and enters its sole halting state after exactly

$$
2n+3+\max\{z,-z-1\}
$$

steps. In particular, an initially halted machine gives a three-step run.

Use numbered states and symbols, with the start state and blank distinguished, and primitive
recursive tuple and list codes for the tables. Computability means a total computable function
on codes, with the specified behaviour required on valid inputs only.

## Depends on

- [Halting of a single-tape machine](tm0-halts-on.md)
- [Turing machines that halt on returning to the left end](../../../undecidable-problems/extended-finite-automata/emptiness-of-realtime-alternating-automata/left-end-halting-turing-machines.md)
- [Computability on codes in a mapping reduction](../halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Primitive recursive coding of a finite type](primcodable-of-fintype.md)
- [Recursive functions are Turing-computable](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Expansion

The component results are the two-step simulation of an instruction on the folded tape,
the exact length of the return to the marker and computability of the finite table translation.

## Sources

- ATLAS, [Halting of a single-tape machine](tm0-halts-on.md) and [Turing machines that halt on returning to the left end](../../../undecidable-problems/extended-finite-automata/emptiness-of-realtime-alternating-automata/left-end-halting-turing-machines.md), for the machine conventions.
- ATLAS, `Cslib.Turing.SingleTapeTM.FoldedTape.encode` and `Cslib.Turing.SingleTapeTM.FoldedTape.step_encode`, for the folded tape convention. The compilation with this first-return time is derived here.
