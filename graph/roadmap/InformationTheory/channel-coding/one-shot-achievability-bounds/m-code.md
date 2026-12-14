# Code with $M$ messages for a channel

An $M$-code for a channel is an encoder from $M$ messages to channel inputs and a decoder from channel outputs to messages or an error symbol, each possibly randomized; with a uniformly distributed message, it defines the random message, channel input, channel output and decoded message.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$, the channel, and let $M \ge 1$ be an integer. Write $[M] = \{1, \dots, M\}$, let $e$ be a symbol not in $[M]$, and give $[M]$ and $[M] \cup \{e\}$ the σ-algebras of all their subsets. An $M$-code for $P_{Y \mid X}$ is a pair $(f, g)$ of an encoder $f$, which is a Markov kernel $P_{X \mid W}$ from $[M]$ to $\mathcal X$, and a decoder $g$, which is a Markov kernel $P_{\hat W \mid Y}$ from $\mathcal Y$ to $[M] \cup \{e\}$. A map $f : [M] \to \mathcal X$ is the encoder $m \mapsto \delta_{f(m)}$, and a measurable map $g : \mathcal Y \to [M] \cup \{e\}$ is the decoder $y \mapsto \delta_{g(y)}$. For such deterministic $f$ and $g$, the points $c_m = f(m)$ are the codewords, $\{c_1, \dots, c_M\}$ is the codebook, and $D_m = g^{-1}(\{m\})$ is the decoding region of $m$.

The code defines random elements $W$ of $[M]$, $X$ of $\mathcal X$, $Y$ of $\mathcal Y$ and $\hat W$ of $[M] \cup \{e\}$, the message, the channel input, the channel output and the decoded message, forming the chain $W \to X \to Y \to \hat W$: for $m \in [M]$, $\hat m \in [M] \cup \{e\}$ and measurable $A \subseteq \mathcal X$ and $B \subseteq \mathcal Y$,

$$\mathbb P[W = m, X \in A, Y \in B, \hat W = \hat m] = \frac{1}{M} \int_A \int_B P_{\hat W \mid Y}(\{\hat m\} \mid y) \, P_{Y \mid X}(dy \mid x) \, P_{X \mid W}(dx \mid m).$$

## Remarks

The source, paraphrased: an $M$-code for $P_{Y \mid X}$ is an encoder/decoder pair $(f, g)$ of possibly randomized functions $f : [M] \to \mathcal X$ and $g : \mathcal Y \to [M] \cup \{e\}$, randomized ones being identified with the kernels $P_{X \mid W}$ and $P_{\hat W \mid Y}$; deterministic ones are described by their codewords, codebook and decoding regions; and the code is chained with the channel into the Markov chain $W \to X \to Y \to \hat W$ with $W$ uniform on $[M]$, the probability space of all that follows (Definition 17.1, its footnote 1 and (17.1), p. 342 of the copy read, and p. 343). The lecture notes state: "An $M$-code for $P_{Y \mid X}$ is an encoder/decoder pair $(f, g)$ of (randomized) functions" and "The underlying probability space for channel coding problems will always be $W \xrightarrow{f} X \xrightarrow{P_{Y \mid X}} Y \xrightarrow{g} \hat W$" (Definition 14.1 and the note after it, p. 147). The source writes the joint law of $(W, X, Y, \hat W)$ only for discrete spaces; the page writes it for measurable spaces as the law of that chain, and adds that $[M]$ and $[M] \cup \{e\}$ carry all their subsets as measurable sets.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 17.1, Definition 17.1 and (17.1), pp. 342–343; Markov kernels, Definition 2.10, p. 29.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 14.1, Definition 14.1, p. 147.
