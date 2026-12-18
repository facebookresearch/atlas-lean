# Li–Yang: a 3.1n − o(n) circuit lower bound for an explicit function

Li and Yang proved that every circuit over the full binary basis computing an affine disperser for sublinear dimension has at least 3.1n minus o(n) gates; explicit such dispersers give explicit functions with this circuit lower bound.

**Theorem (Li–Yang, 2022).** Let $B_2$ be the set of all Boolean functions of two inputs, and let circuit size be the number of $B_2$ gates. A function $f : \mathbb{F}_2^n \to \{0,1\}$ is an affine disperser for dimension $d$ if $f$ is non-constant on every affine subspace of $\mathbb{F}_2^n$ of dimension at least $d$. For every function $d : \mathbb{N} \to \mathbb{N}$ with $d(n) = o(n)$ and every family $(f_n)$ of affine dispersers for dimension $d(n)$, every $B_2$ circuit computing $f_n$ has at least $3.1n - o(n)$ gates. Since there are affine dispersers for dimension $o(n)$ computable in polynomial time (for example the Ben-Sasson–Kopparty dispersers for dimension $6n^{4/5}$), some function in $\mathrm{P}$ requires $B_2$ circuits of size $3.1n - o(n)$.

## Expansion

The proof is a refined gate elimination. Each step restricts the input to an affine subspace of codimension one by substituting an affine function of the remaining variables for some variable; an affine disperser restricted to a subspace of dimension at least $d$ remains a disperser for the smaller space. A potential function counts gates together with weighted contributions of troubled gates (gates with fan-out patterns that resist elimination), as in the $(3 + 1/86)n$ bound of Find, Golovnev, Hirsch and Kulikov. Li and Yang analyze configurations of adjacent troubled gates jointly and show that each substitution decreases the potential by at least $3.1$ on average, until the dimension drops to $d(n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Circuits over $B_2$ and gate elimination by affine substitutions.
- Affine dispersers and their behaviour under restriction to affine subspaces.
- An explicit polynomial-time affine disperser for sublinear dimension.

## Depends on

- [Shannon: most Boolean functions need exponential circuits](shannon-hard-function.md)

## Proof depends on

- [Shannon: most Boolean functions need exponential circuits](shannon-hard-function.md)

## Sources

- J. Li and T. Yang, "3.1n − o(n) circuit lower bounds for explicit functions", Proceedings of the 54th Annual ACM Symposium on Theory of Computing (STOC 2022), 1180–1193, [doi:10.1145/3519935.3519976](https://doi.org/10.1145/3519935.3519976) (main theorem); E. Ben-Sasson and S. Kopparty, "Affine dispersers from subspace polynomials", SIAM Journal on Computing 41(4) (2012), 880–914, [doi:10.1137/110826254](https://doi.org/10.1137/110826254) (explicit dispersers, main theorem).
