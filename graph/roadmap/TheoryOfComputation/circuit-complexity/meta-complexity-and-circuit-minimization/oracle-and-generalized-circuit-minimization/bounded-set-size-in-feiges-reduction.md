# Bounding the set sizes in Feige’s reduction

Trevisan’s bounded-set-size argument uses Feige’s multiprover verifier and a partition system. The universe has one copy of the partition system for each random string of the verifier. A set is indexed by a prover, a query and a possible answer; it is assembled from the copies in which that query occurs.

An expansion should identify the verifier and partition-system estimates, then track both the maximum size of an output set and the cover gap under Trevisan’s choice of parameters.

## Depends on

- [The bounded Set Cover problem](bounded-set-cover-number.md)

## Proof depends on

None.

## Sources

- L. Trevisan, [“Non-approximability Results for Optimization Problems on Bounded Degree Instances”](https://lucatrevisan.github.io/pubs/stoc01.pdf), STOC 2001, §3, “Feige’s Reduction and Set Cover”.
