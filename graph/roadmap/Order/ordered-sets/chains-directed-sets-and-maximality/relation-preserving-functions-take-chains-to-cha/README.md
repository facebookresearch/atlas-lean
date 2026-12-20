# Relation-preserving functions take chains to chains

Let $r$ be a binary relation on a type $X$ and $s$ one on $Y$. A chain is a subset in which each pair of distinct elements is related in at least one direction. Suppose $f:X\to Y$ satisfies $s(f(x),f(y))$ whenever $r(x,y)$ holds. For each $r$-chain $C$, its image $f(C)$ is an $s$-chain. No injectivity, transitivity or nonemptiness is assumed.

## Idea

Distinct points of the image must have distinct preimages, even when the function also identifies some other points of the chain.

## Statements

- [Relation-preserving functions take chains to chains (`IsChain.image_of_map_rel`)](relation-preserving-functions-take-chains-to-cha.md).
