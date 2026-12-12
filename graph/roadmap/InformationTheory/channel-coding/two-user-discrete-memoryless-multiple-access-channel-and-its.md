# Two-user discrete memoryless multiple-access channel and its capacity region

A two-user discrete memoryless multiple-access channel is a stochastic map $W(y \mid a, b)$ from finite input
alphabets $\mathcal{A} \times \mathcal{B}$ to a finite output alphabet $\mathcal{Y}$, used memorylessly: the probability of an
output word given two input words of length $n$ is the product of the single-use probabilities. An
$(n, M_1, M_2, \varepsilon)$ code, for a block length $n > 0$ and message sizes $M_1, M_2 > 0$, consists of encoders
$f_1 : [M_1] \to \mathcal{A}^n$, $f_2 : [M_2] \to \mathcal{B}^n$ and a decoder $g : \mathcal{Y}^n \to [M_1] \times [M_2]$ whose average
error probability, the mean over the $M_1 M_2$ message pairs of the probability that $g$ returns a wrong pair, is at
most $\varepsilon$. Let $R^*_n(\varepsilon)$ be the set of rate pairs $(R_1, R_2)$ with $R_1, R_2 \ge 0$ for which an
$(n, M_1, M_2, \varepsilon)$ code with $M_1 \ge 2^{nR_1}$ and $M_2 \ge 2^{nR_2}$ exists; it is empty for $n = 0$. The capacity region is

$$\mathcal{C} = \bigcap_{\varepsilon > 0} \overline{\liminf_{n \to \infty} R^*_n(\varepsilon)},$$

where the set limit inferior consists of the rate pairs that belong to $R^*_n(\varepsilon)$ for all sufficiently
large $n$, and the closure is taken in $\mathbb{R}^2$.

## Remarks

The parts of the definition are stated on their own pages: [two-user block codes](two-user-discrete-memoryless-multiple-access-cha/maccode.md), their
[average error probability](two-user-discrete-memoryless-multiple-access-cha/average-error.md), and the [finite-block achievable rate pairs](two-user-discrete-memoryless-multiple-access-cha/mac-block-achievable-rates.md)
$R^*_n(\varepsilon)$, which are [downward closed in the nonnegative quadrant](two-user-discrete-memoryless-multiple-access-cha/mac-block-achievable-rates-downward.md).

## Sources

- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, Definition 26.1, pp. 268–269. <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>
