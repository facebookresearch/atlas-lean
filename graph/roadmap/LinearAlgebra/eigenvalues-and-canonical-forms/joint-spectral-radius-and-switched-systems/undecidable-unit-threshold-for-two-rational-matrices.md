# The unit joint-spectral-radius threshold is undecidable for two rational matrices

There is no Turing algorithm which, given two $47\times47$ matrices with nonnegative rational entries, always halts and decides correctly whether their joint spectral radius is **at most** $1$. This is the non-strict decision problem; the theorem does not assert undecidability of the strict inequality $\rho<1$.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)

## Proof depends on

See the missing prerequisites below.

## Expansion

A proof needs the fixed-dimension undecidability reduction cited in Theorem 8, not just a variable-dimension undecidability statement.

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §4, Theorem 8, p. 14, which attributes the fixed-dimension result to references 11 and 13.
- V. D. Blondel and J. N. Tsitsiklis, [*The boundedness of all products of a pair of matrices is undecidable*](https://doi.org/10.1016/S0167-6911(00)00049-9), and V. D. Blondel and V. Canterini, [*Undecidable problems for probabilistic automata of fixed dimension*](https://doi.org/10.1007/s00224-003-1061-2). These are the works cited by Ahmadi and Jungers for Theorem 8; the statement above follows the latter theorem.
