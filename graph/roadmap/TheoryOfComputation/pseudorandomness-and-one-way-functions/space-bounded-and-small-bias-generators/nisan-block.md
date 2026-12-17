# Nisan's recursion

For functions h₀, …, hₖ₋₁ from a type to itself, a start point x
and a binary index β₀β₁…βₖ₋₁, the block at that index is x when k = 0. With k + 1 functions
h₀, …, hₖ it is the block at index β₁…βₖ of the recursion on h₁, …, hₖ, started at h₀(x) when
β₀ is `true` and at x when β₀ is `false`.

## Sources

- N. Nisan, "Pseudorandom Generators for Space-Bounded Computation", Combinatorica 12(4) (1992), §3.3 (pp. 454–455), defines the generator by this recursion with the hash functions in reverse order: it splits on the last one, hₖ, which is applied first. The recursion for arbitrary functions on any type is introduced here.
