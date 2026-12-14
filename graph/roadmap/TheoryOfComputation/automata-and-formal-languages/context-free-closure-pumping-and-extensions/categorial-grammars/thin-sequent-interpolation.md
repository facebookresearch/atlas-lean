# Exact-length interpolation for thin Lambek sequents

For each primitive type $p_i$, let $\sigma_i$ count its occurrences in a type or finite sequence. Call a derivable sequent $\Gamma\to A$ *thin* when $\sigma_i(\Gamma A)=2$ for every primitive type occurring in it. If $\Phi$ is nonempty and $\Gamma\,\Phi\,\Delta\to C$ is thin, then there is a type $B$ such that

1. $\Phi\to B$ is thin;
2. $\Gamma\,B\,\Delta\to C$ is thin; and
3. $\lVert B\rVert=|\llbracket\Phi\rrbracket|$, where $\lVert B\rVert$ is the number of primitive-type occurrences in $B$ and the right side is the reduced-word length of the free-group interpretation of $\Phi$.

## Depends on

- [Types of the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)
- [Free-group interpretation preserves Lambek derivability](free-group-interpretation-preserves-derivability.md)

## Proof depends on

- [Occurrence-bounded interpolation for the Lambek calculus](bounded-interpolation.md)
- [Free-group interpretation preserves Lambek derivability](free-group-interpretation-preserves-derivability.md)

## Proof sketch

Apply occurrence-bounded interpolation. Thinness and the parity of occurrence counts in derivable sequents force each primitive type to occur either zero or twice in each resulting sequent. The free-group equality for the original sequent then shows that the reduced word for $\llbracket\Phi\rrbracket$ contains exactly the primitive-type occurrences of the interpolant, giving the length equality.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 3, Lemma 4, pp. 431–432.
