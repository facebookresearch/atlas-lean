# One-level replacement with an explicit message-entropy penalty

Let $P$ be a probability law of a signal $S$ uniform on the unit sphere of $\mathbb R^d$, a message $W$ in a finite measurable space with measurable singletons, and $\lfloor d/32\rfloor$ rows $X$ such that $(S,X)$ is the uniform sphere law times the law of independent standard Gaussian rows; $W$ may depend on $(S,X)$ in any way. Append independent standard Gaussian rows to reach width $\lfloor d/4\rfloor$ in the actual experiment, and replace all the rows by $\lfloor d/4\rfloor$ independent standard Gaussian rows in the fresh one. There are absolute constants $C>0$ and $d_0$ such that for every $d\ge d_0$ and every such law, the fresh exposed information $I(S;W\mid G,GS)$ is at most the actual one plus $C\big[d+\log(1+d+H(W))+H(W)/d\big]$, where $H(W)$ is the Shannon entropy in nats of $W$. No bound on $H(W)$ is assumed.

## Idea

Exposed information measures how much the message still says about the signal once the rows and their exact labels are seen. Replacing the actual rows, which may be coupled to the message, by fresh independent ones can raise it, and this bound limits the increase. The penalty separates a fixed geometric part of order $d$ from the parts that depend on the message entropy. Unlike the [replacement at the critical block width](../critical-row-replacement.md), which assumes $H(W)\le d^2$ and pays order $d$, this bound assumes no entropy bound and keeps the entropy-dependent terms explicit. In the source's proof, the message is refined by a label recording the dyadic scale and the logarithmic level of the largest normalized ball mass of its posterior. The comparison is made for the refined message, and the price of the label is paid by entropy bounds.

## Statements

- [One-level replacement with an explicit message-entropy penalty](one-level-replacement-bound.md): the main statement.
- [Replacement bound with a critical-refinement penalty](replacement-with-a-critical-refinement-penalty.md): the general comparison that the main statement specializes, used in its proof.
- [Critical refinement of a signal–message law](critical-refinement.md): the label and refined message in that comparison's penalty.
- [Entropy of the critical label](critical-refinement-entropy.md): bounds the entropy terms of that penalty, used in the proof.
- [Row relative entropy is at most the message entropy](row-relative-entropy-at-most-message-entropy.md): bounds the row term of that penalty, used in the proof.

## Sources

- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md), openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
- [Accompanying manuscript: Replacing Gaussian observations in memory-constrained inference](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), an unrefereed preprint dated September 27, 2026: Section 5.1.
