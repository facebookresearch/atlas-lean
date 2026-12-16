# Dual checks and single-coordinate repair

Let $C$ be a linear code, $R$ a set of
observed positions and $i\notin R$ an erased position. The observations determine $c_i$ if and
only if there is a check in $C^\perp$ supported on $R\cup\{i\}$ with a nonzero coefficient at
$i$. Equivalently, one choice of coefficients on $R$ recovers $c_i$ for every word of $C$.
The determination condition assumes no linearity of the decoder. The field need not be finite.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §19.6, Exercise 19.2(1)–(2), pp. 387–388, for a finite-field code with bounded locality. The equivalences here hold for one specified repair set over any field.
