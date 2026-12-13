# One sub formula nonpos

For `p > 1`, `0 < F ≤ 1`, and `pricingPotential (fun _ => F) p ≤ D`, the closed-form scalar
update `Fp' = p * F / (p * exp (-D) + (p - 1) * F * (1 - exp (-D)))` satisfies `1 - Fp' ≤ 0`
(`Fp'` is an algebraic witness, not necessarily a CDF value).
