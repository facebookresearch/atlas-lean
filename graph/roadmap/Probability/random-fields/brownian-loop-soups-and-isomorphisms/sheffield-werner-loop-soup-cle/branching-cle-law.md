# The rooted branching definition of $\mathrm{CLE}_\kappa$

Fix $8/3<\kappa\le4$ and take the unit disk with a specified boundary root, for example $1$. Use Sheffield's continuum exploration tree with radial $\mathrm{SLE}(\kappa;\kappa-6)$ branches from that root to interior targets. To construct the tree, use a countable dense set of targets: branches to two targets agree up to time change until they separate the targets, and then evolve in the respective remaining domains. Use the symmetric excursion choice $\beta=0$ and the parameter $\mu=0$ of Sheffield's definition in this range, including at $\kappa=4$.

For a target $z$, normalize its remaining component by the radial map sending $z$ to the origin. Use the continuous lift of the angular difference between the driving and force points, starting at zero. The loop-closure times are the visits to a new integer multiple of $2\pi$ after the last visit to a different multiple, as in §4.3. The nested loops $L_j^z$ around $z$ are the *completed* loops extracted at these times by that construction, including the extension of the initial branch arc when needed. Take the collection of these loops from the tree, identify repeated curves, forget orientation and parametrization, and retain only the outermost loops. The law of this nonnested collection is the branching law denoted $\mathrm{CLE}_\kappa$ here.

The definition fixes the root; it does not assume independence of that root or impose the simple CLE axioms as part of the definition. The branching construction and the axiomatic description are compared in the characterization and identification theorems.

## Depends on

- [Schramm's conformal invariance and domain Markov characterization](../../../percolation/schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)

## Expansion

Define the radial force-point SLE branch, including the excursion continuation and the $\kappa=4$ convention. State the coupling for distinct targets before and after disconnection and the extension from the dense target set. Then give the loop-closure and completed-loop construction of §4.3 before taking the outermost loops. A single chordal SLE law does not specify the tree or the loop extraction.

## Sources

- S. Sheffield, *Exploration trees and conformal loop ensembles*, Duke Math. J. 147 (2009), 79–129, [doi:10.1215/00127094-2009-007](https://doi.org/10.1215/00127094-2009-007), §§4.2–4.4, checked in [arXiv:math/0609167v2](https://arxiv.org/abs/math/0609167v2).
- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. 176 (2012), 1827–1917, [doi:10.4007/annals.2012.176.3.8](https://doi.org/10.4007/annals.2012.176.3.8), §1.2 and §8 for the branching law used in Theorem 1.4.
