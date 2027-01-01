# Row information of an actual message is at most its entropy

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $\mathcal S$ and $\mathcal X$ be measurable spaces, with $\mathcal X$ standard Borel and nonempty, and let $\mathcal W$ be a countable measurable space whose singletons are measurable. Let $P$ be a probability measure on $(\mathcal S\times\mathcal W)\times\mathcal X$, the joint law of $(S,W,X)$, and let $\nu$ on $\mathcal S$ and $\gamma$ on $\mathcal X$ be probability measures such that the law of $(S,X)$ under $P$ is $\nu\otimes\gamma$. The row $X$ may depend on $W$. Write $P_{S,W}$ for the law of $(S,W)$, $\pi$ for the law of $W$, and

$$
H(W)=\int-\log\pi(\{w\})\,d\pi(w)\in[0,\infty]
$$

for the Shannon entropy of $W$ in nats. If $H(W)<\infty$, then the row information

$$
I=D\bigl(P\,\big\|\,P_{S,W}\otimes\gamma\bigr),
$$

the relative entropy of $P$ from the product of its $(S,W)$-marginal with $\gamma$, is finite and $I\le H(W)$.

## Depends on

- [Relative entropy of measures](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Chain rule for the relative entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)

## Expansion

The proof also uses the development's bound for a countable variable: for a probability measure on $\mathcal A\times\mathcal W$ whose $\mathcal W$-marginal has finite entropy, the relative entropy from the product of its marginals is finite and at most that entropy (`countable_information_le_entropy`). Give it a page and list it here.

## Sources

- [Claimed proof of `OAI.CurrentProjection.rowInformation_le_entropy`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L215-L237); [claimed proof of `OAI.CurrentProjection.countable_information_le_entropy`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Entropy.lean#L142-L172).
- [*Replacing Gaussian observations in memory-constrained inference*, display (17) in the proof of Proposition 3.2, p. 12](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf#page=12), stated there for Gaussian rows as $\mathbb E_{S,W}D(K_{S,W}\,\|\,\gamma_m)=I(X;W\mid S)\le H(W)<\infty$, where $K_{s,w}$ is the conditional law of $X$; claimed (preprint, 27 Sep 2026).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
