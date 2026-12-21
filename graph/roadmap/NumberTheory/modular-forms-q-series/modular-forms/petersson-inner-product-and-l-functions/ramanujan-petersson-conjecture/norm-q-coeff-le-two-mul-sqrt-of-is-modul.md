# The Ramanujan–Petersson bound for the eigenform of an elliptic curve

Let `N ≥ 0`, let
`f ∈ S₂(Γ₀(N))` be a cusp form of weight `2` on `Γ₀(N)` with `q`-expansion coefficients `a_n(f)`,
and let `W` be a Weierstrass curve over `ℤ` such that every prime dividing the discriminant
`Δ(W)` divides `N`. Suppose that for every prime `p ∤ N` at which `W` has good reduction,
`a_p(f) = p + 1 - #W(𝔽_p)` is the trace of Frobenius of the reduction of `W` modulo `p` (the
coefficient condition of `WeierstrassCurve.IsModularModelOfLevel`). Then

$$|a_p(f)| \le 2\sqrt{p}$$

for every prime `p ∤ N`.

Every such `p` is a good prime of `W`, and the bound is Hasse's bound
`(p + 1 - #W(𝔽_p))² ≤ 4p` (`HasseBoundWanted.hasse_bound`) for the reduction of `W` modulo `p`.

Darmon, *Rational points on modular elliptic curves* (2004), §1.3, p. 6: "`N_p = p + 1 − a_p`,
where the 'error term' `a_p` satisfies Hasse's inequality … `|a_p| ≤ 2√p`".
