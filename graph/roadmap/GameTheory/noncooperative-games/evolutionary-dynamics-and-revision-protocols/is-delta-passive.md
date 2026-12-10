# `δ`-passive revision protocol

A revision protocol `T` is `δ`-passive with storage
function `S` and dissipation function `P`, both functions of pairs `(x, p)`, when on
`simplex n ×ˢ univ`:
* `S ≥ 0` and `P ≥ 0`;
* at every `(x, p)` with `x` in the simplex, `S` has a derivative `D` within
  `simplex n ×ˢ univ` such that `D (V, u) ≤ -P (x, p) + u ⬝ᵥ V` for every `u`, where
  `V = meanDynamic T x p` (the inequality `∂S/∂x V + ∂S/∂p u ≤ -P + uᵀV`);
* `P` is Lipschitz on `simplex n ×ˢ closedBall 0 r` for every `r`, that is, on bounded sets of
  payoffs;
* `S (x, p) = 0` exactly when `V = 0`, and `P (x, p) = 0` exactly when `V = 0`.

Pairs carry the sup norm of the product.

## Sources

- N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Assumption 2, conditions (10a)–(10c), with a Lipschitz `P`, after M. J. Fox and J. S. Shamma (2013). Asking for `P` to be Lipschitz only on bounded sets of payoffs, and reading the derivative of `S` as a derivative within `simplex n ×ˢ univ`, is not stated in the cited source.
