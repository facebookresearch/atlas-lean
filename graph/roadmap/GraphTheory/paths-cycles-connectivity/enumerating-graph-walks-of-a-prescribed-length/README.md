# Enumerating graph walks of a prescribed length

Let $G$ be a locally finite simple graph with decidable vertex equality and with each vertex’s neighbours given as a finite type. For vertices $u,v$ and a natural number $n$, Mathlib constructs the finite set of all walks of length $n$ from $u$ to $v$. For $n=0$ it is the singleton consisting of the empty walk when $u=v$, and is empty otherwise. For length $n+1$ it prepends the edge from $u$ to each possible first neighbour $w$ to the length-$n$ walks from $w$ to $v$. The vertex set itself need not be finite; if it is empty there are no endpoints to choose.

## Idea

Local finiteness makes the recursion branch finitely often even in an infinite graph. In a finite graph one can use these finite sets to decide reachability: if a walk exists, a shortest one never needs to repeat a vertex.

## Statements

- [The finite set of walks of length n between two vertices](the-finite-set-of-walks-of-length-n-between-two.md)
