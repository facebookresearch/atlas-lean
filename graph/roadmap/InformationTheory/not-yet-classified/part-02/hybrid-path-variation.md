# Total variation along an adaptive path is bounded by average conditional errors

Two sequential laws on a finite alphabet use rows $K(h,\cdot)$ and $L(h,\cdot)$ after
history $h$. For any horizon, the total variation between their word laws is at most the
sum, over steps, of the row total variations averaged over histories from $K$. Equivalently,
accumulate the current row distance plus the $K$-expectation of the remaining cost. The bound
uses the first law's actual prefix probabilities, not suprema over histories. Zero entries
are allowed in either row, and the initial history can be arbitrary (latest letter first).

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, Exercise I.43(b), displayed hybrid-path inequality, p. 183. The exercise asks for a sum of conditional total variations averaged under prefix laws. The finite-kernel recursion for any starting history, with both path laws explicitly normalized, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
