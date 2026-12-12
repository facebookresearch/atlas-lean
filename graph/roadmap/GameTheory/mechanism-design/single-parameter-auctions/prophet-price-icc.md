# Prophet prices on `(aᵢ, bᵢ)`

The reserve prices `rᵢ(τ)` of
`UnitDemandPricing.RegularValues.reservePrice` at the cutoff `τ = R / 2`, where `R` is the expected
revenue of the virtual-score auction `optimalPayIcc` under the product of the value laws. They do
not depend on any order. Each price is at least `a i` (`left_le_prophetPriceIcc`); if no interior
value reaches `τ`, the price is `max τ (b i) ≥ b i`. Under the hypotheses of
`half_integral_sum_optimalPayIcc_le_sequentialPostedPriceRevenue`, `R` is the optimal expected
revenue and, with at least one bidder, equals `E[maxᵢ φᵢ(vᵢ)⁺]`.
