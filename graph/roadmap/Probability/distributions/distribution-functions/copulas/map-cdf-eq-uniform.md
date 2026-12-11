# Probability integral transform

Let `m` be a probability measure on `ℝ` whose distribution
function `F = cdf m` is continuous. Then `F` pushes `m` forward to the uniform law on `[0, 1]`
(Lebesgue measure restricted to `[0, 1]`): if `X` has law `m`, then `F(X)` is uniform on `[0, 1]`.

It extends `QuantileLink.cdf_pushforward_eq_volume_restrict_Icc`, which also assumes `F` strictly
increasing, and is the case of a continuous `F` of `map_distribTransform_prod`.

## Sources

- the case of a continuous distribution function of L. Rüschendorf, *On the distributional transform, Sklar's theorem, and the empirical copula process*, J. Statist. Plann. Inference 139 (2009), 3921–3927, Proposition 2.1, as quoted in F. Oertel, *An analysis of the Rüschendorf transform - with a view towards Sklar's Theorem*, arXiv:1312.4997v3, §1.
