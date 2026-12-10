# Cond Gain

The gain of switching `j → k` conditional on the recommendation `j`: the unconditional pair
gain `∑ s, ψ s * switchGain cost i j k s` divided by the probability
`EmpiricalJointLaw.marginal ψ i j` that `i` is told `j`. When that probability is zero the
quotient is `0` by convention; the results below use it only when the probability is positive.
