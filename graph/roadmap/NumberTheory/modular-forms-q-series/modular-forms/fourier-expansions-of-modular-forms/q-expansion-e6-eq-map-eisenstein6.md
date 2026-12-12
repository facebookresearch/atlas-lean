# The `q`-expansion of `E₆` has integer coefficients

The `q`-expansion
(`UpperHalfPlane.qExpansion 1`) of the weight-`6` Eisenstein series `ModularForm.E₆` is the image
in `ℂ⟦X⟧` of the integer power series `TateCurve.eisenstein6 = 1 - 504 ∑_{n ≥ 1} σ₅(n) Xⁿ`,
whose constant term is `1` (`TateCurve.constantCoeff_eisenstein6`).

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 19, Lemma 19.5, p. 3: "g₃(τ) = (8π⁶/27)(1 − 504 ∑\_\{n=1\}^∞ σ₅(n)qⁿ)", with "σₖ(n) = ∑\_\{d|n\} dᵏ" and "q = e^\{2πiτ\}"; the normalization `g₃ = (8π⁶/27) E₆` is not proved here.
