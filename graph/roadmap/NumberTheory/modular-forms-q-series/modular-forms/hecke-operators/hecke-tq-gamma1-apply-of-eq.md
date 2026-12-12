# The `T_p` of `CuspForm.heckeTq` for `Γ₁(N)` is one double coset operator

For a prime `p`
not dividing `N` and any weight `k`, the operator `T_p` of `CuspForm.heckeTq` for `Γ = Γ₁(N)` is the
double coset operator of `(1 0; 0 p)`. At weight `2` this is Shimura's `T_p`. The proof uses, as a
separate input, that the integral `β` with `det β = p` and `β ≡ (1 0; 0 p) (mod N)` lie in `Δ_p`,
which is the double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)` (`mem_doubleCoset_diag_Gamma1_iff`).
