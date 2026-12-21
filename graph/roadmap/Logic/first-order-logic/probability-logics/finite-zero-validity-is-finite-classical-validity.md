# Validity in 0-logic over finite models is finite classical validity

Let $\mathcal L$ be a first-order language with a countable signature, possibly with equality. An $\mathcal L$-sentence $\phi$ is [finitely $0$E-valid](finite-epsilon-validity.md), that is, $(\mathcal M, \mathcal D) \models_0 \phi$ for every finite [$0$-model](epsilon-model.md) $(\mathcal M, \mathcal D)$ for $\mathcal L$, if and only if $\phi$ is finitely classically valid, that is, $\mathcal M \models \phi$ for every $\mathcal L$-structure $\mathcal M$ with finite universe.

The page assumes that $\mathcal L$-structures have nonempty universes.

## Remarks

The source's claims beyond the statement above. Theorem 3.5.1 (Section 3.5, p. 42) states the page's claim for any countable first-order language, together with the matching claim for countable $0$E-validity and classical validity. Its proof (p. 42) calls the direction from finite classical validity to finite $0$E-validity obvious and, for the converse, evaluates a finitely $0$E-valid sentence in each classical model of size $n$ with the uniform distribution, under which $\forall$ in $0$E-logic agrees with the classical $\forall$, so that every finite classical model satisfies the sentence. The source does not say whether first-order models may be empty; the page adds the assumption that they are nonempty.

## Depends on

- [Finite ε-validity](finite-epsilon-validity.md)
- [ε-models](epsilon-model.md)
- [ε-truth in a structure with a probability measure](epsilon-truth.md)

## Proof depends on

- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Sources

- G. Yang, "Computability of validity and satisfiability in probability logics over finite and countable models", *Journal of Applied Non-Classical Logics* 25(4), pp. 324–372, 2015, doi:[10.1080/11663081.2016.1139967](https://doi.org/10.1080/11663081.2016.1139967). The published version was not read; read in arXiv:1410.3059v2 ([arXiv](https://arxiv.org/abs/1410.3059v2)), the latest arXiv version, whose numbering and page numbers are given: the definition of finite classical validity after Definition 2.3.5, p. 12, and Theorem 3.5.1 and its proof, p. 42.
