# The Pólya urn law is beta-binomial

**The Pólya urn law is beta-binomial** (Dewan and Uecker 2025, Proposition 1). For `b + w > 0`,
the number of blue balls after `t` steps is `b` plus a beta-binomial variable with `t` trials and
shape parameters `b` and `w`: `polyaUrnReal b w t k = betaBinomialPMF t b w (k - b)` for `k ≥ b`,
and `0` for `k < b`.
