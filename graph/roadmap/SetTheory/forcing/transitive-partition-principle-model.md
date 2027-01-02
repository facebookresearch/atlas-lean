# The Partition Principle without choice: the model-extension question

Let $M$ be an externally countable transitive collection of elements of the ambient ZF set universe (not a code for a set required to belong to that universe). Its membership structure satisfies Pairing, Union, Power Set, full Separation and Collection, Infinity and Choice. Suppose $K\in M$ is a transitive well-ordered cardinal in the ground sense: no ground-coded injection sends it into a smaller ordinal, it does not embed into $\omega$ by a ground function, no ground function from an ordinal below $K$ is cofinal in it, and for each ground cardinal $\kappa<K$ the ground power set of $\kappa$ embeds by a ground function into an ordinal below $K$. Under these hypotheses, is there a transitive collection $N$ containing $M$ pointwise, realizing ZF including its schemas, in which every surjection $X\to Y$ implies some injection $Y\to X$, but Choice fails? In the conclusion all sets/functions in those sentences are interpreted in $N$; no ordinal-indexed Choice clause is asserted.

The [related consistency question](partition-principle-relative-consistency.md) has a different premise and conclusion. The cited challenge specifies the question; it is not being used as a proof.

## Sources

- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PartitionPrinciple.lean#L262-L274) and [its definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PartitionPrinciple.lean).
- B. Venkataramani, [*Axiom of Choice and the Partition Principle*](https://macsphere.mcmaster.ca/bitstream/11375/26637/2/venkataramani_brinda_202106_msc.pdf), MSc thesis, McMaster University, 2021, abstract, p. iii (asks whether the Partition Principle implies choice, and conjectures that it does not, i.e. that some model of ZF satisfies the Partition Principle but not choice).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
