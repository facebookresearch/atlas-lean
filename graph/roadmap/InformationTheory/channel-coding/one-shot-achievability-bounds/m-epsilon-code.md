# Code with $M$ messages and average error probability at most $\varepsilon$

An $(M, \varepsilon)$-code for a channel is a code with $M$ messages whose decoded message differs from a uniformly distributed message with probability at most $\varepsilon$.

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces, let $P_{Y \mid X}$ be a Markov kernel from $\mathcal X$ to $\mathcal Y$, let $M \ge 1$ be an integer and let $\varepsilon$ be a real number. For an [$M$-code](m-code.md) $(f, g)$ for $P_{Y \mid X}$, with message $W$, uniform on $[M] = \{1, \dots, M\}$, and decoded message $\hat W$, the average error probability of $(f, g)$ is

$$P_e(f, g) = \mathbb P[W \ne \hat W].$$

An $(M, \varepsilon)$-code for $P_{Y \mid X}$ is an $M$-code $(f, g)$ for $P_{Y \mid X}$ with $P_e(f, g) \le \varepsilon$.

## Remarks

The source, paraphrased: the average error probability of a code is $P_e(f, g) = \mathbb P[W \ne \hat W]$, and a code $(f, g)$ is an $(M, \epsilon)$-code for $P_{Y \mid X}$ if $P_e(f, g) \le \epsilon$ (Section 17.1, the second performance metric and Definition 17.2, p. 343 of the copy read). The lecture notes state: "$P_e \triangleq \mathbb P[W \ne \hat W]$ - Average error probability" (Section 14.1.1, p. 148) and "A code $(f, g)$ is an $(M, \epsilon)$-code for $P_{Y \mid X}$ if $f : [M] \to \mathcal X$, $g : \mathcal Y \to [M] \cup \{e\}$, and $P_e \le \epsilon$" (Definition 14.2, p. 148).

The source's claims beyond the statement above. Polyanskiy, Poor and Verdú define the notion with a strict inequality: "A codebook and a decoder whose average probability of error is smaller than $\epsilon$ are called an $(M, \epsilon)$-code (average probability of error)" (Section II, p. 4 of the copy read).

## Depends on

- [Code with $M$ messages for a channel](m-code.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 17.1, Definition 17.2, p. 343.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 14.1.1 and Definition 14.2, p. 148.
- Y. Polyanskiy, H. V. Poor and S. Verdú, Channel coding rate in the finite blocklength regime, *IEEE Transactions on Information Theory* 56(5) (2010) 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769); read in the authors' copy dated 14 October 2010, <https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf>, with its page numbers: Section II, p. 4.
