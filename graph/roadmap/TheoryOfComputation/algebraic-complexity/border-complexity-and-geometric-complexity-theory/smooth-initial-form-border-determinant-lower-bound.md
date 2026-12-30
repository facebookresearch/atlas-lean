# Border determinant bounds from smooth initial forms

Let $g\in\mathbb C[X_0,\ldots,X_{d-1}]$, $a\in\mathbb C^d$, and $d,r\ge2$. The degree-$r$ part $G$ of $g(a+X)$ is nonzero, the lower homogeneous parts vanish, and the only common zero of $G$ and all its first partial derivatives is $0$. For every size-$n$ border determinant of $g$, $(r-1)(d-1)/(4e)\le n$. A size-$n$ border determinant means $n>0$ and a sequence of determinants of $n\times n$ complex affine-linear pencils, convergent to the polynomial coefficient by coefficient (for every monomial). A size-$n$ exact determinant means $n>0$ and equality with one determinant of such a pencil.

## Depends on

- [Border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md)

## Proof depends on

- [Border determinants under substitution, scaling and limits](border-determinants-under-substitution-scaling-and-limits.md)
- [The lowest homogeneous component keeps a border determinant](lowest-homogeneous-component-keeps-a-border-determinant.md)
- [Border determinant lower bound for smooth forms](smooth-form-border-determinant-lower-bound.md)

## Proof outline

If $g$ has a size-$n$ border determinant, so does its translate $g(a+X)$, and then so does the degree-$r$ part $G$, since the lower parts vanish. $G$ is homogeneous of degree $r$ and smooth in the stated sense, so the bound for smooth forms applies with $d$ variables. The hypothesis $G\ne0$ is not used: for $d\ge1$ smoothness already excludes $G=0$, whose zero set is all of $\mathbb C^d$. For $r=d=2$ the bound is $1/(4e)<1\le n$.

## Sources

- OpenAI, complete Lean proof of [`smooth_initial_form_lower_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/InitialForm.lean#L125-L155), whose first conjunct is this statement and whose second is the exact-determinant bound, which the repository's [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.json) names as the solution of its [challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.lean#L35-L53), permitting only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
