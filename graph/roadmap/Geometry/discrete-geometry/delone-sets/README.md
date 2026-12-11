# Delone sets

In a metric space $(X,d)$, a Delone set consists of a subset $D$ and two chosen positive radii. Its packing radius $p$ separates the points of $D$: distinct $x,y\in D$ satisfy $d(x,y)>p$. Its covering radius $R$ reaches every point of $X$: for each $x\in X$ there is a $y\in D$ with $d(x,y)\le R$.

## Statements

- [Packing and covering radii of a Delone set](packing-and-covering-radii.md)
- [Uniform discreteness at the packing radius](uniform-discreteness.md)
- [Relative density at the covering radius](relative-density.md)
- [A small open ball contains at most one Delone point](small-open-balls.md)
- [Delone sets under bi-Lipschitz bijections](bilipschitz-images.md)
- [Delone sets under isometric bijections](isometric-images.md)

## In Mathlib

- [A Delone set in a nonempty metric space is nonempty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/AperiodicOrder/Delone/Basic.lean#L95 "Delone.DeloneSet.nonempty").
