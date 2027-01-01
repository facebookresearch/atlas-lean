# LinWordEq compression transports solutions

A block or pair compression of a word equation is sound for every sequence of guesses. Guesses that agree with a given solution also transport that solution to the compressed equation, including its solution word.

Let $S$ solve $U = V$, and call $S(U) = S(V)$ its solution word. Fix the old alphabet $\Gamma$ of letters present in the equation just before the phase's block compression. A fresh letter is outside $\Gamma$ and is not already in use; all occurrences of the same block, or of the same ordered pair, compressed in one operation get the same new letter. The word operations are:

- **Block compression for $\Gamma$:** replace every maximal run $a^k$ with $a \in \Gamma$ and $k \ge 2$ by one fresh letter. Leave singleton runs unchanged.
- **Pair compression for $\Gamma_\ell,\Gamma_r$:** for disjoint subsets of $\Gamma$, replace every adjacent $ab$ with $a \in \Gamma_\ell$ and $b \in \Gamma_r$ by one fresh letter. The eligible pairs do not overlap, since a letter in an overlap would have to belong to both subsets.

For the equation operation, first pop the relevant parts of the values guessed for variables: the maximal initial and final runs for block compression, or just an initial letter in $\Gamma_r$ and a final letter in $\Gamma_\ell$ for pair compression, when these exist. Popping a part means inserting it explicitly at each occurrence of the variable and deleting it from the residual value. An empty value contributes no letters; a value consisting of a single run is not popped twice. Remove the variable if the residual value is empty. Then apply the corresponding word operation to the explicit letters of the equation, treating variables as separators for that operation.

If the guesses agree with $S$, the resulting equation $U' = V'$ has a solution $S'$ whose solution word is the corresponding word compression of $S(U)$. For each surviving variable $X$, $S'(X)$ is the same word compression of the residual value of $S(X)$ after popping. Conversely, on any branch that returns a satisfiable equation, the input equation was satisfiable. The first direction explains why popping is needed: an occurrence to be compressed that straddles a variable boundary must be exposed rather than missed.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recompression operations are sound](../recompression/recompression-operations-are-sound.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 2, "The algorithm" and Lemma 1 (pp. 95:3–95:4).
