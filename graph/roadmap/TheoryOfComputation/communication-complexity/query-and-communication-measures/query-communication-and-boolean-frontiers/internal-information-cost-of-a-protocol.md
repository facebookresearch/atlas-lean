# Internal information cost of a protocol

Let $\mathcal{X}$ and $\mathcal{Y}$ be finite sets (the inputs of Alice and of Bob) and $\mathcal{Z}$ a finite set of outputs.

- A *private-coin protocol* is a rooted tree. Each internal node is owned by Alice or by Bob, and its internal children are owned by the other player; the children are labelled by binary strings that form a prefix-free code; and it carries a map from its owner's input set to probability distributions on its children. Each leaf is labelled by an output in $\mathcal{Z}$. On inputs $(x, y)$ the run starts at the root; at an internal node its owner samples a child from the distribution its owner's input gives and sends its label; the run ends at a leaf, whose label is the output. The protocol is deterministic when every such distribution is concentrated on one child.
- A *protocol* $\pi$ (public-coin) is a probability distribution on private-coin protocols: the parties first sample, with shared randomness $R$, a private-coin protocol $\pi_R$ and then run it. Its *transcript* $\pi(x, y)$ is the public randomness followed by all the messages sent, and its *communication complexity* $\mathrm{CC}(\pi)$ is the largest number of bits sent in any run.

Let $\mu$ be a probability distribution on $\mathcal{X} \times \mathcal{Y}$, let $(X, Y)$ have distribution $\mu$, and let the randomness of $\pi$ be independent of $(X, Y)$. The *internal information cost* of $\pi$ under $\mu$ is

$$\mathrm{IC}_\mu(\pi) = I\bigl(\pi(X, Y); X \mid Y\bigr) + I\bigl(\pi(X, Y); Y \mid X\bigr),$$

the information the transcript reveals to each party about the other's input, where $I(A; B \mid C) = H(A \mid C) - H(A \mid B, C)$ is conditional mutual information, with entropies in bits.

## Remarks

The [randomized protocols](../../randomized-communication-protocols/randomized-protocol.md) of the communication-complexity pages are the special case of deterministic nodes, binary messages and Boolean output.

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Section 3.1 (Definitions 3.2 and 3.4) and Section 3.2 (protocols, Figure 2, Definition 3.9, the transcript and the internal information cost of a protocol). The same paper is arXiv:1106.3595v1, <https://arxiv.org/abs/1106.3595v1>, which numbers Claim 6.1 and Theorem 6.2 as Claim 6.2 and Theorem 6.3.
