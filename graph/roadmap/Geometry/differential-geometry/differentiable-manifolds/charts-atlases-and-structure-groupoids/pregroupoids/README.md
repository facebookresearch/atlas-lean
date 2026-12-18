# Pregroupoids

On a topological space $H$, a pregroupoid is a predicate $P(f,U)$ for functions $f:H\to H$ and subsets $U\subseteq H$, with four requirements:

1. If $P(f,U)$ and $P(g,V)$ hold and $U$, $V$ and $U\cap f^{-1}(V)$ are open, then $P(g\circ f,U\cap f^{-1}(V))$ holds.
2. $P(\mathrm{id},H)$ holds.
3. If $U$ is open and each $x\in U$ has an open neighbourhood $V$ with $P(f,U\cap V)$, then $P(f,U)$ holds.
4. If $U$ is open, $f=g$ on $U$, and $P(f,U)$ holds, then $P(g,U)$ holds.

## Idea

The predicate tests one direction of a map at a time. The associated groupoid uses it in both directions.

## Statements

- [A local predicate on maps of a model space](a-local-predicate-on-maps-of-a-model-space.md)
- [The structure groupoid defined by a pregroupoid](the-structure-groupoid-defined-by-a-pregroupoid.md)

## Background

- [Structure groupoid](../structure-groupoid/README.md)

## Sources

- Mathlib, [`Pregroupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/StructureGroupoid.lean#L275 "Pregroupoid").
