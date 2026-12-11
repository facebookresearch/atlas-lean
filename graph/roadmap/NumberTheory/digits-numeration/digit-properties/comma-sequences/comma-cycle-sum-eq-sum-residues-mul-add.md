# Computing a comma cycle sum from residues

The cycle sum `commaCycleSum b d u` equals
the sum of the integer residues `(m * d - u) mod b` over `0 ≤ m < b / gcd(b, d)`, multiplied by
`b`, plus `d * (b / gcd(b, d))`.
