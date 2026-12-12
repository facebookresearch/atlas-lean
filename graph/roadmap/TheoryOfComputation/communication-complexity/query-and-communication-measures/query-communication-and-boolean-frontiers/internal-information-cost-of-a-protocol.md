# Internal information cost of a protocol

Let $\mathcal{X}$ and $\mathcal{Y}$ be finite sets (the inputs of Alice and of Bob) and $\mathcal{Z}$ a finite set of outputs.

- A *private-coin protocol* is a rooted tree. Each internal node is owned by Alice or by Bob, and its children are owned by the other player; the children are labelled by binary strings that form a prefix-free code; and it carries a map from its owner's input set to probability distributions on its children. Each leaf is labelled by an output in $\mathcal{Z}$. On inputs $(x, y)$ the run starts at the root; at an internal node its owner samples a child from the distribution her input gives and sends its label; the run ends at a leaf, whose label is the output. The protocol is deterministic when every such distribution is concentrated on one child.
- A *protocol* $\pi$ (public-coin) is a probability distribution on private-coin protocols: the parties first sample, with shared randomness $R$, a private-coin protocol $\pi_R$ and then run it. Its *transcript* $\pi(x, y)$ is the public randomness followed by all the messages sent, and its *communication complexity* $\mathrm{CC}(\pi)$ is the largest number of bits sent in any run.

Let $\mu$ be a probability distribution on $\mathcal{X} \times \mathcal{Y}$, let $(X, Y)$ have distribution $\mu$, and let the randomness of $\pi$ be independent of $(X, Y)$. The *internal information cost* of $\pi$ under $\mu$ is

$$\mathrm{IC}_\mu(\pi) = I\bigl(\pi(X, Y); X \mid Y\bigr) + I\bigl(\pi(X, Y); Y \mid X\bigr),$$

the information the transcript reveals to each party about the other's input, where $I(A; B \mid C) = H(A \mid C) - H(A \mid B, C)$ is conditional mutual information, with entropies in bits. For $f : \mathcal{X} \times \mathcal{Y} \to \mathcal{Z}$, the protocol $\pi$ *computes $f$ with error $\rho$ under $\mu$* when its output differs from $f(X, Y)$ with probability at most $\rho$, over $(X, Y)$ and the protocol's randomness. The *internal information complexity* of $f$ is the infimum

$$\mathrm{IC}_\mu(f, \rho) = \inf \bigl\{ \mathrm{IC}_\mu(\pi) : \pi \text{ computes } f \text{ with error } \rho \text{ under } \mu \bigr\},$$

which need not be attained by any protocol.

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Section 1 (the internal information cost $\mathrm{IC}^i_\mu(f, \rho)$), Section 3.1 (Definitions 3.2 and 3.4), Section 3.2 (protocols, Figure 2, Definition 3.9, the transcript and the internal information cost of a protocol) and Section 6.2 (the infimum).
