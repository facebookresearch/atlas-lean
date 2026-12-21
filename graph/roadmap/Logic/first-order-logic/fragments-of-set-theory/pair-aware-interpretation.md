# Pair-aware interpretations of set and map variables

The *set variables* $\mathit{SVars} = \{x, y, z, \ldots\}$ and the *map variables* $\mathit{MVars} = \{f, g, h, \ldots\}$ form two disjoint infinite sets, and $\mathit{Vars} = \mathit{SVars} \cup \mathit{MVars}$. Let $V$ be the von Neumann [cumulative hierarchy](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md). An *assignment* is a map $M : \mathit{Vars} \to V$. For a [pairing function](pairing-function.md) $\pi$ and a set $s \in V$, the *pairs of $s$* are the members of $s$ that are values of $\pi$:

$$
\mathrm{Pairs}_\pi(s) = \{u \in s : u = \pi(v_1, v_2) \text{ for some } v_1, v_2 \in V\}.
$$

A *pair-aware interpretation* is a pair $I = (M^I, \pi^I)$ of an assignment $M^I$ and a pairing function $\pi^I$ with $\mathrm{Pairs}_{\pi^I}(M^I f) = M^I f$ for every map variable $f$: each map variable is assigned a set all of whose members are $\pi^I$-pairs, possibly the empty set. It assigns sets to variables and to pair terms $[x, y]$ by

$$
I x = M^I x, \qquad I[x, y] = \pi^I(I x, I y)
$$

for all variables $x, y$.

For a finite set $W \subseteq \mathit{Vars}$, an assignment $M'$ is a *$W$-variant* of an assignment $M$ if $M x = M' x$ for every $x \in \mathit{Vars} \setminus W$, and a pair-aware interpretation $J$ is a *$W$-variant* of a pair-aware interpretation $I$ if $M^J$ is a $W$-variant of $M^I$ and $\pi^J = \pi^I$.

## Remarks

The source's claims beyond the statement above. From p. 227 on, the source calls pair-aware interpretations simply interpretations.

## Depends on

- [Pairing functions on the von Neumann universe](pairing-function.md)
- [The cumulative hierarchy in ZF](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §2, pp. 225–227.
