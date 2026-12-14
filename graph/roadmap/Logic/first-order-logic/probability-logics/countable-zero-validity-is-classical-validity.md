# Validity in 0-logic over countable models is classical validity

Let $\mathcal L$ be a first-order language with a countable signature, possibly with equality. An $\mathcal L$-sentence $\phi$ is [countably $0$E-valid](countable-epsilon-validity.md), that is, $(\mathcal M, \mathcal D) \models_0 \phi$ for every countable [$0$-model](epsilon-model.md) $(\mathcal M, \mathcal D)$ for $\mathcal L$, if and only if $\phi$ is classically valid, that is, $\mathcal M \models \phi$ for every $\mathcal L$-structure $\mathcal M$.

The page assumes that $\mathcal L$-structures have nonempty universes.

## Remarks

The source states: "**Theorem 3.5.1.** For any countable first order language, the set of finitely 0E-valid sentences is exactly the set of finitely classically valid sentences. The set of countably 0E-valid sentences is exactly the set of classically valid sentences." (Section 3.5, p. 42) For the finite case its proof assigns the uniform distribution to a classical model of size $n$, observes that "in such 0-models, $\forall$ has the same interpretation as classically", and adds: "The proof works the same for countable validities, except that for countably infinite models, we instead ascribe the exponential distribution $\mathcal D(n) = \frac{1}{2^n}$." (p. 42). It also states: "Note that by the Lowenheim-Skolem theorem, what would be the concept of “countably classically valid” coincides with unrestricted validity in first order logic." (Section 2.3, p. 12). The source does not say whether first-order models may be empty; the page adds the assumption that they are nonempty.

## Depends on

- [Countable ε-validity](countable-epsilon-validity.md)
- [ε-models](epsilon-model.md)
- [ε-truth in a structure with a probability measure](epsilon-truth.md)

## Proof depends on

- [Downward Löwenheim–Skolem theorem](../../model-theory/downward-lowenheim-skolem-theorem.md)
- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Geometric number of trials](../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)

## Sources

- G. Yang, "Computability of validity and satisfiability in probability logics over finite and countable models", *Journal of Applied Non-Classical Logics* 25(4), pp. 324–372, 2015, doi:[10.1080/11663081.2016.1139967](https://doi.org/10.1080/11663081.2016.1139967). The published version was not read; read in arXiv:1410.3059v2 ([arXiv](https://arxiv.org/abs/1410.3059v2)), the latest arXiv version, whose numbering and page numbers are given: the remark on the Löwenheim–Skolem theorem after Definition 2.3.5, p. 12, and Theorem 3.5.1 and its proof, p. 42.
