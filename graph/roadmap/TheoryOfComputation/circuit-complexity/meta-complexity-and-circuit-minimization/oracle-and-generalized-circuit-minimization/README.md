# Oracle and Generalized Circuit Minimization

Variants of circuit minimization with a fixed oracle, an oracle table given in the input, or arbitrary generator sets, and what is known about their hardness.

## Minimum discrete complexity

With only coordinate sets as generators, [discrete complexity equals the minimum gate count](coordinate-generators-and-circuit-size.md) for circuits with variable inputs, binary AND and OR, unary NOT, and no constant gates; the related [ordinary MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md) also allows and counts constant gates. Ilango, Loff and Oliveira observe that MDCP belongs to NP (Definition 3 and the paragraph following it). Their hardness proof uses additional generators indexed by sets in a bounded Set Cover instance.

- [Discrete complexity of a set](discrete-complexity-of-a-set.md)
- [The Minimum Discrete Complexity Problem](minimum-discrete-complexity-problem.md)
- [Circuit size from coordinate generators](coordinate-generators-and-circuit-size.md)
- [The bounded Set Cover problem](bounded-set-cover-number.md)
- [Bounding the set sizes in Feige’s reduction](bounded-set-size-in-feiges-reduction.md)
- [Gap hardness for bounded Set Cover](bounded-set-cover-gap.md)
- [Block generators indexed by a set system](cover-indexed-block-generators.md)
- [Critical targets in the block construction](critical-block-targets.md)
- [Description length of a block construction](encoding-short-block-constructions.md)
- [A random block target is critical with high probability](random-block-targets-are-critical.md)
- [A cover gives a short union construction](covers-give-short-union-constructions.md)
- [Generator operands in a set construction](generator-operands-in-a-construction.md)
- [Recovering a cover from a construction of a critical target](recovering-a-cover-from-a-construction.md)
- [Encoding the instances of the block reduction](block-reduction-instance-encoding.md)
- [Randomized NP-hardness of the Minimum Discrete Complexity Problem](randomized-hardness-of-mdcp.md)

In §3.3, the authors use a complete family of generators, meaning that distinct points have distinct generator-membership vectors. For a nonempty target they label each such vector by whether its point lies in the target. Lemma 13 identifies constructions of cost at most $s$ with circuits of size at most $s$ agreeing with those labels. This gives randomized NP-hardness for the list-of-points form of Partial-MCSP (Definition 2; see [Succinct MCSP](../../minimum-circuit-size-problem/succinct-mcsp.md)), not a reduction to a full partial truth table. With further ideas the authors prove [randomized hardness for multi-output MCSP](../../minimum-circuit-size-problem/multi-output-mcsp-np-hard.md) (Theorem 4).

Source: R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, §§1.1.1, 3.2–3.3 and 4.

## Oracle circuit minimization

- [MOCSP: circuit minimization with an oracle truth table in the input](mocsp-circuit-minimization-with-an-input-oracle.md)
- [MOCSP is NP-hard under randomized reductions](mocsp-is-np-hard-under-randomized-reductions.md)
- [Oracle circuit minimization MCSP^A and MKTP^A](oracle-circuit-minimization-mcsp-a.md)
- [Oracle MCSP for strong oracles is not hard under weak reductions](oracle-mcsp-for-strong-oracles-is-not-hard-under-weak-reductions.md)
