# Boolean negation is polynomial-time computable

With the canonical bitstring encoding of Booleans, the function that sends true to false and false to true is polynomial-time computable.

## Depends on

- [Bitstring encodings](../../complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md)
- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Wrapping a bit in a list takes polynomial time](../../complexity-classes/the-classes-p-np-and-conp/boolean-closure-of-canonical-p/is-poly-time-singleton.md)
- [Duplicating a bit list takes polynomial time](../../complexity-classes/the-classes-p-np-and-conp/boolean-closure-of-canonical-p/is-poly-time-dup.md)
- [Combining the heads of a pair takes polynomial time](../../complexity-classes/the-classes-p-np-and-conp/boolean-closure-of-canonical-p/is-poly-time-heads.md)
- [Polynomial-time functions are closed under composition](../../turing-machines/multi-tape-and-multi-stack/composition-of-multi-stack-machines/comp-2.md)

## Sources

- The [`polyNot` lemma](https://github.com/facebookresearch/atlas-lean/blob/cbf6e033f2508778238586d04e90e1ed4aa72752/CSLibExt/Complexity/KeyTheorems/PolynomialHierarchyCollapse.lean#L186) states and proves the result for Boolean negation.
- The [proof of `hnot` in `polyVerify`](https://github.com/facebookresearch/atlas-lean/blob/cbf6e033f2508778238586d04e90e1ed4aa72752/CSLibExt/Complexity/NPComplete/LongestCommonSubsequenceLongestCommonSubsequenceMemNP.lean#L549) proves the same result using the four prerequisites above.
