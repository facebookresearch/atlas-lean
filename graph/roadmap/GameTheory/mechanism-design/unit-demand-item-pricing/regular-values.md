# Regular marginal value laws

**Regular marginal value laws** (CHK 2008, §2, Definition 4). For each item `i`, the
support interval has finite endpoints `a i < b i`. Its density `f i` is integrable there,
positive on the open interior and has integral one. Its virtual valuation `t - (1 - F t) / f t`
is nondecreasing on the interior. No endpoint value of the density is prescribed; in particular
it may vanish at the lower endpoint, as for `F t = t²` on `[0, 1]`.

These conditions apply to each marginal separately. The joint law used in `expectedRevenue` and
`noSaleProb` is the product of those marginals.
