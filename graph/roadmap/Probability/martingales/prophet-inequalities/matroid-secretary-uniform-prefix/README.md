# Matroid secretary selection with a uniform observation prefix

For every matroid on all $n$ labels, there is a measurable online rule with a finite seed law, both fixed before the nonnegative weights. It rejects a seed-chosen number of initial arrivals and is feasible at every prefix. The observation prefix comes from a uniform permutation independent of the seed; the suffix may depend on the weights, the prefix, and the whole seed. For every measurable arrival order satisfying this constraint, the reward is integrable and its expectation is at least $2^{-293}$ of the offline optimum.

## Idea

The random order is required only during observation. After that the rule still has to compete when the remaining labels arrive in the worst order, even if the adversary knows the rule's unused random choices.

## Statements

- [Matroid secretary guarantee after a uniform observation prefix](secretary-guarantee.md)
- [The label set of a fixed-length uniform prefix](fixed-length-prefix-label-set.md): the law of the observed set at a given length.
- [A binomial-length uniform prefix has a Bernoulli label set](binomial-length-prefix-mask.md): the law after averaging the length.
- [Reconstruction from a table of finite conditional laws](finite-conditional-table.md): a finite seed can contain all conditional draws before arrivals.
- [Guarded replay of the hidden-vector rule](guarded-hidden-rule-replay.md): identifies the accepted sets with the hidden rule when the mask agrees, and with the empty set otherwise.
