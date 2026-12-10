# Relative Singular Homology Kernel Iso Of Contractible Ambient

Canonical iso `H_{n+1}(X,A) ≅ ker(H_n(A) → H_n(X))` when `X` contractible.

For `S = C(A) → C(X) → C(X,A)`, `H_{n+1}(X)=0` gives `δ` mono by `mono_δ`.
Exactness at `H_n(A)` is `homology_exact₁`, so `δ` is a kernel of
`H_n(A) → H_n(X)`. Comparison of the two kernel limits via
`conePointUniqueUpToIso` yields the canonical iso.
