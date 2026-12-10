# Positive-excess score exceedance

`ScoreAtLeast l s n` holds when `0 < l`,
`0 < excess l n` and `s ≤ score l (excess l n)`. Zero-mean sites and counts not strictly
exceeding their mean do not satisfy it, regardless of Lean's values for division and logarithm
off domain.
