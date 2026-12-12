# Unconditional Lower Bounds for MCSP and MKTP

Lower bounds for MCSP and MKTP against AC0[p] circuits, De Morgan formulas, one-tape Turing machines and branching programs, proved without unproven assumptions.

## Branching programs for MKTP

The retired roadmap page explains the repeated-block encoding as follows. If two equal blocks occur at positions $i$ and $j$, omit block $j$ and keep all the surviving blocks in their original order. Record both original positions: $i$ identifies the surviving block to copy, and $j$ says where to reinsert the copy. For an $n$-bit string, the two positions together take $O(\log n)$ bits.

- [Labeled-edge size of a branching program](branching-program-labeled-edge-size.md)
- [Number of subfunctions on a block](block-subfunction-count.md)
- [Nečiporuk’s subfunction bound for deterministic programs](neciporuk-deterministic-subfunction-bound.md)
- [Nečiporuk’s subfunction bound for nondeterministic and parity programs](neciporuk-nondeterministic-subfunction-bound.md)
- [KT compression of a repeated block](kt-compression-of-a-repeated-block.md)
- [Conditional bitwise description length](conditional-bitwise-description-length.md)
- [Kolmogorov–Levin chain rule for encoded pairs](plain-kolmogorov-chain-rule-for-pairs.md)
- [Symmetry of information at a block boundary](symmetry-of-information-at-a-block-boundary.md)
- [Equal MKTP subfunctions give short conditional descriptions](equal-mktp-subfunctions-give-short-descriptions.md)
- [Extending a family of distinguishable MKTP restrictions](separating-mktp-restrictions.md)
- [Exponentially many subfunctions of threshold MKTP](exponentially-many-mktp-subfunctions.md)
- [Integer block parameters in the MKTP size bounds](integer-blocks-for-the-mktp-size-bounds.md)
- [Deterministic branching program lower bound for MKTP](deterministic-branching-program-size-for-mktp.md)
- [Nondeterministic and parity branching program lower bound for MKTP](nondeterministic-and-parity-program-size-for-mktp.md)

## Other lower bounds

- [Concentration of circuit complexity under product distributions](concentration-of-circuit-complexity.md)
- [Constant-depth formula minimization is hard for majority](constant-depth-formula-mcsp-is-hard-for-majority.md)
- [Majority and NC1 reduce to MCSP in AC0](majority-and-nc1-reduce-to-mcsp-in-ac0.md)
- [MCSP is not in AC0(p)](mcsp-is-not-in-ac0-p.md)
- [MCSP requires nearly quadratic De Morgan formulas](mcsp-requires-nearly-quadratic-formulas.md)
- [MKTP is hard on average for AC0(p)](mktp-is-hard-on-average-for-ac0-p.md)
- [Nondeterministic branching program lower bound for MCSP](nondeterministic-branching-program-lower-bound-for-mcsp.md)
- [One-tape Turing machine lower bound for MCSP](one-tape-turing-machine-lower-bound-for-mcsp.md)
