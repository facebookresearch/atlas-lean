# Schensted's theorem on insertion tableaux and increasing subsequences

Let $k\ge 1$ and let $r=(r_1,\dots,r_k)$ be a list of integers. Read it from left to right and build a tableau, starting from the empty one. An incoming letter $x$ goes into the first row as follows. If every entry there is smaller than $x$, it is added at the end of the row. Otherwise it takes the place of the first entry that is greater than or equal to $x$, and the entry it displaces goes into the next row by the same rule, and so on down the rows. Write $\mathrm{Ins}(r)$ for the tableau at the end. Its rows are strictly increasing and its columns weakly increasing.

For the first row this is a scan that keeps a minimum for each position. After any number of letters, the $j$-th entry is the smallest number in which $j$ of these letters, picked in order and strictly rising, can end. At the end of the list this gives: the size of the first row of $\mathrm{Ins}(r)$ is the largest number of letters that can be picked from $r$ in order so that each is strictly larger than the one before. Equal letters never count together.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define the bump operation on a row, with the first entry greater than or equal to the incoming letter as the displaced one, and prove that repeated bumping keeps rows strictly and columns weakly increasing (Bruns and Conca, 2003, §4).
- Prove the invariant of the scan by induction on the number of letters read: the $j$-th entry of the first row is the least possible last letter of $j$ strictly rising letters. Its length statement is the theorem, which Bruns and Conca (2003, §4, Theorem 4.8) state without proof, citing Schensted 1961.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §4, Theorem 4.8; §5, proof of Theorem 5.3. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
