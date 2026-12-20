# Locales and the frame of open sets

The category of locales is the opposite of the category of frames, where a frame is a complete lattice in which finite meets distribute over arbitrary joins and a frame homomorphism preserves finite meets and arbitrary joins: a locale is a frame, and morphisms of locales are frame homomorphisms in the reverse direction.

## Idea

The open sets of a space form a frame, so every space gives a locale; a locale behaves like a space described by its open sets alone, possibly without enough points.

## Statements

- [Locales as the opposite of frames (`Locale`)](locales-as-the-opposite-of-frames.md)

## In Mathlib

- [The open sets of a space form a frame, functorially in the space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/CompHaus/Frm.lean#L21 "topCatOpToFrm")
- [The points of a frame are its frame homomorphisms to truth values](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Category/FrameAdjunction.lean#L55 "Locale.PT")
