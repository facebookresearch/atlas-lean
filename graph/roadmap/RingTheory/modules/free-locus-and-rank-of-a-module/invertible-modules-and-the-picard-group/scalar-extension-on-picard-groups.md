# Extension of scalars on Picard groups

A unital homomorphism $f:R\to S$ between commutative semirings induces a group homomorphism $\operatorname{Pic}(R)\to\operatorname{Pic}(S)$. It sends the class of an invertible $R$-semimodule $L$ to $[S\otimes_R L]$, with the $R$-action on $S$ given by $f$ and the $S$-action on the tensor product on the first factor. No flatness or injectivity of $f$ is required.

## Sources

- Charles A. Weibel, [*The K-book*, Chapter I](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.I.pdf), author’s chapter PDF of 1 September 2012, §3, Proposition 3.2, p. 16, for commutative rings. The pinned map is defined for any homomorphism of commutative semirings.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CommRing.Pic.mapRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L579 "CommRing.Pic.mapRingHom").
