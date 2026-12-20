# The zero, singleton and doubleton slices force separation of an entire split-count law

A positive summable total-count mass on the natural numbers is split into two counts.
Conditional on the total, each ordered bit word with $i$ ones and $j$ zeros has weight
$B(i,j)>0$, with unit weight at the empty word. Marginalizing the next bit gives the
Pascal recursion, so the splitting rule is exchangeable and consistent across totals.
Write $J(i,j)$ for the joint mass, including the number of bit orders. Suppose slices
one and two are each proportional to slice zero as functions of the second count.
Then the whole joint table factors: its cross products with the zero row and column
agree at every entry. The total mass's successive ratios, multiplied by the next count,
must be an arithmetic progression with slope in $[0,1)$. Thus two conditional slices
suffice without specifying a parametric law for either the splitting bias or the total.
Normalizing the supplied summable masses does not affect any conclusion.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64. Vadhan specifies the uniform joint law of two distinct hash evaluations. The two-slice test and the restriction on the total-count ratios are proved here.
