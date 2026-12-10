# Counting palindromes by leading halves

For a base `b ≥ 2`, a bound `m` with `k + 1` base-`b` digits, and a residue `r < q`
with `b ≡ 1 [MOD q]`, the palindrome count splits into two counts of leading halves.
Write `P = b ^ ((k + 1) / 2)` and `H = m / P`. The upper bounds are exclusive: the prefixes
for even digit length run below `H` if `k` is odd and below `P` otherwise; those for odd digit
length use the other bound. Their residue tests are `2 * x ≡ r [MOD q]` and
`2 * (x / b) + x % b ≡ r [MOD q]`, respectively. Subtract the two zero prefixes when `r = 0`.
The last prefix `H` contributes separately if its reflection `C` fits below or at `m` and
passes the residue test for its digit length.
