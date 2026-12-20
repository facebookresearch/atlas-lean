# Fair vertex-reachability probability as an exact count

On a finite directed graph with $n$ vertices, each vertex independently survives with probability
$1/2$, equivalently the surviving vertex set is uniform over all $2^n$ masks. For any endpoints
and any repetition-free vertex enumeration, their connection probability equals the shortcut
count divided by $2^n$. Two masks inducing the same edges remain separate outcomes.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft, Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>. The example specifies fair node failures and a factor of $2^{-n}$ multiplying the favorable count. Here the masks index vertices; both endpoints of a surviving path must be present.
