# Sent and unsent codewords of a random codebook

When the codewords are drawn independently from the input law $P_X$ and message $j$ is sent, the sent codeword and the channel output have the joint law $P_{X,Y}$, and any other codeword is independent of them with law $P_X$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$, let $P_X$ be a probability measure on $\mathcal X$, and let $P_{X,Y}$ be the joint law on $\mathcal X \times \mathcal Y$, with $P_{X,Y}(A \times B) = \int_A P_{Y \mid X}(B \mid x) \, P_X(dx)$ for measurable $A \subseteq \mathcal X$ and $B \subseteq \mathcal Y$. Let $M \ge 1$ be an integer and $[M] = \{1, \dots, M\}$. Let $c_1, \dots, c_M$ be independent random elements of $\mathcal X$, each with law $P_X$; let $W$ be uniform on $[M]$ and independent of $(c_1, \dots, c_M)$; and let $Y$ be a random element of $\mathcal Y$ whose conditional law given $(W, c_1, \dots, c_M)$ is $P_{Y \mid X}(\cdot \mid c_W)$, so that $(W, c_W, Y)$ is the message, channel input and output of the [$M$-code](m-code.md) with codewords $c_1, \dots, c_M$. Then for every $j \in [M]$ and all measurable $A, \bar A \subseteq \mathcal X$ and $B \subseteq \mathcal Y$,

$$\mathbb P[c_j \in A, \, Y \in B \mid W = j] = P_{X,Y}(A \times B),$$

and for every $k \in [M]$ with $k \ne j$,

$$\mathbb P[c_j \in A, \, c_k \in \bar A, \, Y \in B \mid W = j] = P_{X,Y}(A \times B) \, P_X(\bar A).$$

That is, given $W = j$ the triple $(c_j, c_k, Y)$ has the law of $(X, \bar X, Y)$ for a random pair $(X, Y)$ with law $P_{X,Y}$ and a random element $\bar X$ with law $P_X$ independent of $(X, Y)$.

## Remarks

The source's claims beyond the statement above. The lecture notes observe that, for Theorems 15.1 and 15.2, it suffices that the random codewords be pairwise independent (note after Theorem 15.2, p. 158). The book adds that the dependence-testing bound and Shannon's bound stay valid unchanged when the codewords $\{c_i\}$ are drawn by any other procedure, not necessarily i.i.d., that gives them the prescribed marginal and makes them pairwise independent (Section 18.3, p. 357 of the copy read).

## Depends on

- [Code with $M$ messages for a channel](m-code.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: (18.1), p. 350; proof of Theorem 18.5, step (a), p. 355; proof of Theorem 18.6, p. 356; Section 18.3, remark on pairwise independent codewords, p. 357.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: proof of Theorem 15.1, p. 156; note after Theorem 15.2, p. 158.
- Y. Polyanskiy, H. V. Poor and S. Verdú, Channel coding rate in the finite blocklength regime, *IEEE Transactions on Information Theory* 56(5) (2010) 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769); read in the authors' copy dated 14 October 2010, <https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf>, with its page numbers: proof of Theorem 18, p. 16.
