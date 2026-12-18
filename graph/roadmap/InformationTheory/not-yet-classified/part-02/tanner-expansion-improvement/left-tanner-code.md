# Left-vertex Tanner code with ordered check ports

Let $F$ be a field, $L$ the coordinate set, $R$ the check set, and $d$ a natural number. Each
check $v$ has an injection $p_v$ from the $d$ port indices to $L$. Given a length-$d$ linear
code $D$ over $F$, take the subspace of words $x:L\to F$ for which $x\circ p_v$ belongs to
$D$ at every check. The port order is part of the specification of each check.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, Definition 11.4.1 and Theorem 11.4.4, pp. 215–217. This uses left-vertex symbols and allows any coefficient field.
