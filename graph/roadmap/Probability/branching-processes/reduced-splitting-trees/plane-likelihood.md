# Plane Likelihood

The function `x ↦ q · ∏_{i<k} f(xᵢ)` on real tuples of length `k`, in plane order;
for `k = 0` its value is `q`. The definition assumes no positivity, support, or density.

For the stopped-law interpretation, let `ν` be the common probability law of i.i.d. depths,
`q = P(H>T)`, and suppose `∫_{A ∩ (0,T)} f(x) dx = ν.real(A ∩ (−∞,T])` for every measurable
`A`. Thus `f` represents the entire retained measure, not just its part inside `(0,T)`;
in particular, an atom at `T` is retained but cannot be represented by this density.
For measurable sets `Bᵢ`, the integral over `∏_{i<k} (Bᵢ ∩ (0,T))` is the joint probability
`q · ∏_{i<k} ν.real(Bᵢ ∩ (−∞,T])` of those `k` depths followed by a strict exceedance.
No positive count mass is needed for this joint rectangle identity.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, p. 5, equation (1) (oriented likelihood); rectangle and normalization identities here.
