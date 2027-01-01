# Radial Gibbs data with an extended partition integral and a normalized-log operator

Supply
the configurational ensemble in every finite Euclidean dimension $d$. Its configurations are ordered
position tuples with product Lebesgue measure; its energy is the sum, over unordered pairs of
distinct labels, of the radial potential at their Euclidean distance. For positive inverse
temperature $\beta$ the weight is $\exp(-\beta E)$ at finite energy $E$ and zero at positive
infinite energy. If the potential is $+\infty$ at every radius strictly below a nonnegative radius
$r$, then at positive inverse temperature any configuration with two distinct labels at distance
strictly less than $r$ has zero weight. The partition integral over $N$ particles has the factor
$1/N!$ and includes no momentum variables.

The extended partition is a nonnegative Lebesgue integral, so it may be infinite. The finite
potential variant also records the source's real integral. Its potential is defined on all
nonnegative distances, including zero: lifting a finite potential does not introduce a collision
exception. In dimension three its coordinate cube of side length $L$ is $[0,L]^3$.

Particle counts are the natural floor of density times box volume. `normalizedLogLimit` records
limits of $c\log Z/A$ for a partition family $Z$, with the endpoint's coefficient `c` and
denominator `A` left explicit. For a cube of nonnegative side length $L$, take the corners $0$ and
$(L,\dots,L)\in\mathbb R^d$; the volume denominator is $L^d$, and the particle denominator is `N`.
For free energy the coefficient is $-1/\beta$; this parameterization also retains other endpoint
coefficients. `limUnder` records a limiting function without asserting that a thermodynamic limit
exists. The finite-potential formulas hold for every real-valued potential, hence in particular for
bounded potentials.

## Sources

- the definitions in `ComparatorChallenges/ContinuumTransition.lean`, lines 10–45, `ComparatorChallenges/RadialDensityInterval.lean`, lines 12–55, and `ComparatorChallenges/RadialTransition.lean`, lines 12–55, in https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean .
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
