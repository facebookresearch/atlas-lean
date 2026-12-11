# Symbolic popping exposes the visible maximal blocks

Fix a prefix–suffix structure for a word equation. The procedure `CutPrefSuffImp` replaces a variable $X$ declared to be a single block by $a_X^{x_X}$. Otherwise it puts $a_X^{x_X}$ to the left of $X$ and $b_X^{y_X}$ to its right, removing the residual $X$ if its remaining image is guessed empty. Here $a_X,b_X$ are the specified first and last letters, and the lengths $x_X,y_X$ are parameters, not guessed integers.

For choices made according to a nonerasing solution, the parametrized visible maximal blocks for its prefix–suffix structure are exactly the parametrized explicit maximal blocks after this operation. The residual variable is removed when its image after the two cuts is empty.

## Depends on

- [Prefix–suffix structures and parametrized visible maximal blocks](constructing-block-length-systems.md)

## Proof depends on

None.

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §4, Algorithm 10, Lemma 17 and its application to the choices for a given solution in the proof of Lemma 18.
