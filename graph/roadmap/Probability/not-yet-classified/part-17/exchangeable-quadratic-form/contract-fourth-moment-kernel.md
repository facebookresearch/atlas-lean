# Contract fourth Moment Kernel

Contract the exchangeable fourth-moment kernel against a symmetric matrix `A`
with zero row sums. Write `r` for the trace of `A`, `F` for the sum of all its
squared entries, and `D` for the sum of its squared diagonal entries. Then the
contraction is
`D * m4 - 4 * D * m31 + (r^2 + 2 * F - 3 * D) * m22
  + (-2 * r^2 - 4 * F + 12 * D) * m211 + (r^2 + 2 * F - 6 * D) * m1111`.
