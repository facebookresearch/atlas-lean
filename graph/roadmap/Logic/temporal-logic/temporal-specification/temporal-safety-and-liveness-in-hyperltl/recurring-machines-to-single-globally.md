# Recurring two-counter computations reduce to single-globally specifications

Consider nondeterministic machines with two natural-number counters and a finite nonempty list of labeled instructions. An instruction increments one counter or decrements it with saturation at zero, then chooses one of two target instructions; tests one counter for zero and branches on the outcome without changing the counters; or halts with no successor. Every target is an instruction of the machine, and an update leaves the other counter unchanged. A recurring computation is an infinite sequence of legal steps from the first instruction with both counters zero, visiting the first instruction infinitely often. There is a computable map taking each such machine $M$ to a specification $(\psi_M,\varphi_M)$ that is satisfiable exactly when $M$ has a recurring computation. Here $\psi_M$ is an LTL formula, and $\varphi_M$ has one universal trace quantifier followed by two existential trace quantifiers, with matrix $(G\alpha)\land\beta$, where $G$ means truth at every position and $\alpha,\beta$ contain no temporal operators.

## Depends on

- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)

## Proof depends on

- [Trace encoding of counter configurations](counter-configuration-trace-encoding.md)
- [LTL checks a counter-machine step and its countdown](ltl-checks-counter-transitions.md)
- [One globally operator stitches configuration pairs](hyperltl-stitches-configuration-pairs.md)

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", LICS 2022, doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 2.5 and Appendix A, proof of Theorem 3.11.
