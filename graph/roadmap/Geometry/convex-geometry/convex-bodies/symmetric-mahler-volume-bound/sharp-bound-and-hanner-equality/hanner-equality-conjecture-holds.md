# Hanner Equality Conjecture (claim)

The statement that for every `n > 0` and every compact convex `K ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`)
with `0` in its interior and `x ∈ K ↔ -x ∈ K` for every `x`,
`n! * volume K * volume (polarSet K) = 4 ^ n` in `ℝ≥0∞` if and only if `IsHannerPolytope K`. Here
`polarSet K = {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}`, `volume` is Lebesgue measure, and the Hanner polytopes
are the smallest family containing `[-1, 1] ⊆ ℝ¹` and closed under invertible linear images and
under `ℓ∞` sums (products) and `ℓ1` sums (convex hulls of `K × {0} ∪ {0} × L`) of two Hanner
polytopes of positive dimensions.

Fradelizi, Meyer and Zvavitch (2023; arXiv v1) include this characterisation in their Conjecture 2
("with equality if and only if K is a Hanner polytope") and write (§1) that "to find the exact lower
bounds is still an open conjecture".

They write (§3) that the case of equality in dimension 2 "was obtained [...] by Reisner [...] for
centrally symmetric bodies", citing Reisner (1985). Iriyeh and Shibata (2020, abstract) show that
for every 3-dimensional centrally symmetric convex body K "the volume product |K||K∘| is greater
than or equal to 32/3 with equality if and only if K or K∘ is a parallelepiped".

OpenAI, The symmetric Mahler conjecture and its equality cases, OpenAI Math Release preprint
(22 September 2026, github.com/openai/math), claims a proof in every dimension; it is unrefereed.

## Remarks

The first proof of the equality case of the symmetric Mahler conjecture appeared in OpenAI, manuscript of 22 September 2026 (not read; unverified). A more general theorem with all equality cases is due to M. Fradelizi and C. Lin, arXiv:2612.35348 (2026). This proof follows Fradelizi and Lin, Theorem 1.1 at τ = 0, and A. B. Hansen and Å. Lima, Acta Math. 146 (1981), 1–23, §§7.1, 7.6, 7.8–7.10. This proof makes no claim of independence or priority.

This row proves only the equality case; the inequality itself is still a statement to prove on main (`conjecture_holds`).

## Sources

- M. Fradelizi, M. Meyer and A. Zvavitch, Volume product, in Harmonic Analysis and Convexity, De Gruyter (2023), 163–222, doi:10.1515/9783110775389-005 (quoted from arXiv:2301.06131v1); S. Reisner, Random polytopes and the volume-product of symmetric convex bodies, Math. Scand. 57 (1985), 386–392, doi:10.7146/math.scand.a-12124; H. Iriyeh and M. Shibata, Symmetric Mahler's conjecture for the volume product in the 3-dimensional case, Duke Math. J. 169 (2020), no. 6, 1077–1134, doi:10.1215/00127094-2019-0072, abstract.
