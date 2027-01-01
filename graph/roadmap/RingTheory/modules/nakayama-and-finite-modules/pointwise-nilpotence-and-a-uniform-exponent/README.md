# When pointwise nilpotence gives a uniform exponent

Let $R$ be a commutative semiring with identity and $M$ a finitely generated $R$-module whose addition makes it a
commutative monoid. An $R$-linear endomorphism $f$ of $M$ has a power $f^N$ that is the zero endomorphism if and
only if every $x\in M$ satisfies $f^n(x)=0$ for some natural number $n$, which may depend on $x$.

## Idea

A single exponent that works for every vector is a much stronger property than one exponent per vector, but finite
generation closes the gap: an exponent that kills each of finitely many generators kills every linear combination of
them, so the largest of these exponents works for the whole module. For a finite square matrix over $R$ the same
idea gives tests of nilpotence on each column vector, on each row of a power of the matrix, or on each column of a
power, again with exponents that may depend on the vector, row or column.

## Statements

- [A uniform nilpotence exponent on a finitely generated module](uniform-exponent.md)
- [Testing matrix nilpotence on each vector](vectors.md): the matrix form of the main statement.
- [Testing matrix nilpotence one row at a time](rows.md): a row-by-row test on powers of the matrix.
- [Testing matrix nilpotence one column at a time](columns.md): a column-by-column test on powers of the matrix.

## Related results

- [Finitely generated module](../../finitely-generated-module.md)
- [Exists pow apply eq zero](../../../../LinearAlgebra/linear-maps-and-duality/cyclic-locally-nilpotent/exists-pow-apply-eq-zero.md)
- [Strictly lowering a well-founded weight on a basis is locally nilpotent](../../../../LinearAlgebra/linear-maps-and-duality/cyclic-locally-nilpotent/exists-pow-apply-eq-zero-of-forall-mem-s.md)
