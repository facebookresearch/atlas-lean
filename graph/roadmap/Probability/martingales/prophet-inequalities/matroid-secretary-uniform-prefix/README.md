# Matroid secretary selection with a uniform observation prefix

For every matroid on all $n$ labels, there is a measurable online rule and a probability law on a finite seed set, both chosen before the nonnegative weights are fixed. The rule rejects a seed-chosen number of initial arrivals and accepts an independent set at every prefix for every seed, permutation, and nonnegative weight vector.

On any probability space, take a measurable seed with that law and an independent measurable uniform reference permutation. The measurable actual permutation need only agree with the reference in order through the seed-chosen prefix almost surely. Its suffix may depend on the weights, the prefix, and the whole seed. The rule sees only the seed and the actual labelled weights through each decision. For each such experiment the reward is integrable and its expectation is at least $2^{-293}$ times the offline optimum.

## Idea

The random order is required only during observation. After that the rule still has to compete when the remaining labels arrive in the worst order, even if the adversary knows the rule's unused random choices.

## Statements

- [Matroid secretary guarantee after a uniform observation prefix](secretary-guarantee.md)
