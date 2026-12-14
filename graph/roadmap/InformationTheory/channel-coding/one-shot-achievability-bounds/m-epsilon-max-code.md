# Code with $M$ messages and maximal error probability at most $\varepsilon$

An $(M, \varepsilon)_{\max}$-code for a channel is a code with $M$ messages that decodes each message wrongly with probability at most $\varepsilon$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$, let $M \ge 1$ be an integer and let $\varepsilon$ be a real number. For an [$M$-code](m-code.md) $(f, g)$ for $P_{Y \mid X}$, with message $W$, uniform on $[M] = \{1, \dots, M\}$, and decoded message $\hat W$, the maximal error probability of $(f, g)$ is

$$P_{e, \max}(f, g) = \max_{m \in [M]} \mathbb P[\hat W \ne m \mid W = m],$$

the conditional probabilities being given the event $\{W = m\}$ of probability $1/M$. An $(M, \varepsilon)_{\max}$-code for $P_{Y \mid X}$ is an $M$-code $(f, g)$ for $P_{Y \mid X}$ with $P_{e, \max}(f, g) \le \varepsilon$.

## Remarks

The source, paraphrased: the maximum error probability of a code is $P_{e, \max}(f, g) = \max_{m \in [M]} \mathbb P[\hat W \ne m \mid W = m]$, and an $(M, \epsilon)_{\max}$-code must satisfy $P_{e, \max} \le \epsilon$ (Section 17.1, the first performance metric and Definition 17.2, p. 343 of the copy read). The lecture notes state: "$P_{e, \max} \triangleq \max_{m \in [M]} \mathbb P[\hat W \ne m \mid W = m]$ - Maximum error probability" (Section 14.1.1, p. 148) and "Similarly, an $(M, \epsilon)_{\max}$-code must satisfy $P_{e, \max} \le \epsilon$" (Definition 14.2, p. 148).

The source's claims beyond the statement above. Polyanskiy, Poor and Verdú take a codebook $(c_1, \dots, c_M)$ and a possibly randomized decoder $P_{Z \mid Y}$ with values in $\{0, 1, \dots, M\}$: "A codebook with $M$ codewords and a decoder that satisfies $P_{Z \mid X}(m \mid c_m) \ge 1 - \epsilon$ for $m \in \{1, \dots, M\}$ are called an $(M, \epsilon)$-code (maximal probability of error)" (Section II, p. 4 of the copy read).

## Depends on

- [Code with $M$ messages for a channel](m-code.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 17.1, Definition 17.2, p. 343.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 14.1.1 and Definition 14.2, p. 148.
- Y. Polyanskiy, H. V. Poor and S. Verdú, Channel coding rate in the finite blocklength regime, *IEEE Transactions on Information Theory* 56(5) (2010) 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769); read in the authors' copy dated 14 October 2010, <https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf>, with its page numbers: Section II, p. 4.
