# Transport of a measurable structure to WithLp

Let $X$ be a measurable space and $p\in[0,\infty]$. Mathlib’s $\mathrm{WithLp}(p,X)$ is a copy of $X$ tagged with $p$; it is not a quotient of functions modulo almost-everywhere equality. Its measurable structure is the pullback from $X$ by the map forgetting the tag: a set in the copy is measurable precisely when it is the inverse image of a measurable subset of $X$. The definition is unchanged at $p=0$ and $p=\infty$ and also applies when $X$ is empty.

## Idea

Changing an exponent can change a norm on a product without changing which coordinate events are measurable. The measurable structure here is specified before any norm or topology on $X$ is required.

## Statements

- [The pullback sigma-algebra on the exponent-tagged copy](the-pullback-sigma-algebra-on-the-exponent-tagge.md)
