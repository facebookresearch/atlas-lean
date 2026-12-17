# Closed form of Nisan's recursion

For functions h₀, …, hₖ₋₁ from a type to itself, a
start point x and a binary index β₀β₁…βₖ₋₁, the block of Nisan's recursion at that index is
$h_{k-1}^{\beta_{k-1}}(\cdots h_1^{\beta_1}(h_0^{\beta_0}(x)))$, where each exponent selects the
identity when the bit is `false` and one application when it is `true`: the functions are
applied in turn, each exactly when its bit is `true`.

## Sources

- derived here from the recursion of N. Nisan, "Pseudorandom Generators for Space-Bounded Computation", Combinatorica 12(4) (1992), §3.3 (pp. 454–455).
