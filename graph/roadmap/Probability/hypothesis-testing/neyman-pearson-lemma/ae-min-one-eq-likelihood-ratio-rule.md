# Minimizers of the hinge risk agree with the likelihood-ratio rule off ties

Let `ρ` be a
measure on `Ω`, let `f₀ f₁ : Ω → ℝ` be measurable and `ρ`-integrable with `f₀ ≥ 0` `ρ`-almost
everywhere, and let `ω` and `δ` be reals with `δ > 0`. Let `K : Ω → ℝ` be `ρ`-almost
everywhere measurable with `K ≥ 0` `ρ`-almost everywhere and `x ↦ K x * f₀ x` integrable. If
`hingeRisk ρ f₀ f₁ ω δ K ≤ hingeRisk ρ f₀ f₁ ω δ (likelihoodRatioRule f₀ f₁ ω)`, then for
`ρ`-almost every `x` with `f₀ x ≠ ω * f₁ x`, `min (K x) 1 = likelihoodRatioRule f₀ f₁ ω x`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1, Eq. (3).
