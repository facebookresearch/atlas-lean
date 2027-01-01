# The Partition Principle without choice: the consistency question

The consistency question asks whether the following implication holds in the metatheory: if first-order ZF is syntactically consistent, is ZF together with the Partition Principle, choice for ordinal-indexed families, and the negation of unrestricted choice also consistent? The Partition Principle asks for an injection $Y\to X$ whenever there is a surjection $X\to Y$, not necessarily a right inverse of the given surjection.

The [related model-extension question](transitive-partition-principle-model.md) has a different premise and conclusion. The cited challenge specifies the question; it is not being used as a proof.

## Sources

- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PartitionConsistency.lean#L316-L321) and [its definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PartitionConsistency.lean).
- B. Venkataramani, [*Axiom of Choice and the Partition Principle*](https://macsphere.mcmaster.ca/bitstream/11375/26637/2/venkataramani_brinda_202106_msc.pdf), MSc thesis, McMaster University, 2021, abstract, p. iii (asks whether the Partition Principle implies choice, and conjectures that it does not, i.e. that some model of ZF satisfies the Partition Principle but not choice).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
