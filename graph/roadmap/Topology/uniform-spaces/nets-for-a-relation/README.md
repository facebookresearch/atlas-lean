# Nets for a relation

Let $R\subseteq X\times X$ be a relation on a set $X$, and let $S,N\subseteq X$. The set $N$ is a net for $S$ relative to $R$ if for every $x\in S$ some $y\in N$ satisfies $(x,y)\in R$. The centres in $N$ need not belong to $S$, and $R$ need not be symmetric.

## Idea

Suppose $R$ is reflexive and symmetric. Take an inclusion-maximal subset of $S$ with no two distinct points related by $R$. If a point of $S$ were not covered, it could be added without creating a related pair, contradicting maximality. Thus a maximal separated subset supplies a net.

## Statements

- [Covering a set by related centres (`SetRel.IsCover`)](covering-a-set-by-related-centres.md)

## In Mathlib

- [For a reflexive symmetric relation, a maximal separated subset covers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Rel/Cover.lean#L74 "SetRel.IsCover.of_maximal_isSeparated").
