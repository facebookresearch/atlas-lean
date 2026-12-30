# The $L_p$ Brunn–Minkowski inequality for origin-symmetric convex bodies, $0 \le p < 1$ (claim)

`statement` in full, as a statement: for every `n`, every `p` with `0 ≤ p < 1`, all origin-symmetric
convex bodies `K` and `C` in `Ambient n` (compact convex sets with nonempty interior) and every
`t ∈ [0, 1]`, `volume (lpCombination p t K C) ≥ volume K ^ (1 - t) * volume C ^ t`. Here
`lpCombination p t K C` is the Wulff body `{x | ⟪x, u⟫ ≤ f u for every unit vector u}` of
`f u = ((1 - t) * h_K(u) ^ p + t * h_C(u) ^ p) ^ (1 / p)`, and of
`f u = h_K(u) ^ (1 - t) * h_C(u) ^ t` when `p = 0`, where `h_K(u) = sSup {⟪x, u⟫ | x ∈ K}`.

## Sources

- E. Milman, Centro-affine differential geometry and the log-Minkowski problem, arXiv:2104.12408v5 (29 October 2026), §1 (states that the even log-Brunn–Minkowski conjecture, the case $p = 0$, remains open in general for $n \ge 3$); published version: J. Eur. Math. Soc. 27(2) (2025), 709–772, https://doi.org/10.4171/JEMS/1386.
- K. J. Böröczky, E. Lutwak, D. Yang and G. Zhang, The log-Brunn–Minkowski inequality, Adv. Math. 231(3-4) (2012), 1974–1997, https://doi.org/10.1016/j.aim.2012.07.015.
- OpenAI, The logarithmic Brunn–Minkowski conjecture, preprint, listed as result 091 of the OpenAI Research Catalog (4 December 2026), <https://raw.githubusercontent.com/openai/math/refs/heads/main/overview.pdf> (claims a proof of the case $p = 0$ in every dimension; unrefereed).
- One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it.
