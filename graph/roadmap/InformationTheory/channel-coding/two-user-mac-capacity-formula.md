# Single-letter capacity formula for a two-user multiple-access channel

Let $W(y\mid a,b)$ be a discrete memoryless multiple-access channel (MAC) with two senders, finite
nonempty input alphabets $\mathcal A,\mathcal B$ and finite nonempty output alphabet $\mathcal Y$.
There are no input cost constraints. Given the two input words, the output law is the product of the
single-use laws $W$ at the corresponding input pairs.

For a positive block length $n$ and $\varepsilon>0$, let $R_n^*(\varepsilon)$ contain exactly the
nonnegative rate pairs $(R_1,R_2)$ for which sender $i$ can encode its own message into $n$ symbols,
with $M_i\ge 2^{nR_i}$ possible messages for $i=1,2$, and one decoder can recover the pair from the
output word with error probability at most $\varepsilon$. The messages are independent and uniform;
the error event is that at least one decoded message is wrong. The operational capacity region is

$$
\mathcal C(W)=\bigcap_{\varepsilon>0}\overline{\liminf_{n\to\infty} R_n^*(\varepsilon)},
$$

where the set limit inferior requires membership for all sufficiently large $n$.

For each pair of input laws $P_A,P_B$, let $\mathcal P_W(P_A,P_B)$ be the
[rate pentagon](mac-product-input-pentagon.md) computed in bits from the one-use law $P_A P_B W$.
Then

$$
\mathcal C(W)=\overline{\operatorname{conv}\!\left(
\bigcup_{P_A,P_B}\mathcal P_W(P_A,P_B)\right)}.
$$

The union runs over all product distributions $P_A P_B$ on $\mathcal A\times\mathcal B$, not
arbitrary joint input distributions.
The convex hull allows time sharing: take finite convex combinations of rate pairs, possibly from
different pentagons. Both closures are in $\mathbb R^2$. A single choice of input laws need not
give the whole capacity region.

## Depends on

- [Two-user discrete memoryless multiple-access channel and its capacity region](two-user-discrete-memoryless-multiple-access-channel-and-its.md)
- [Finite-block achievable rate pairs](two-user-discrete-memoryless-multiple-access-cha/mac-block-achievable-rates.md)
- [Rate pentagon for a fixed product input law on a two-user MAC](mac-product-input-pentagon.md)

## Proof depends on

- [Time-sharing convexity of the MAC achievable region](time-sharing-convexity-of-the-mac-achievable-region.md)
- [Law of large numbers for information density](law-of-large-numbers-for-information-density.md)
- [Data-processing inequality for the Kullback–Leibler divergence](../information-inequalities/data-processing-inequality/kl-div-map-le.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Lecture Notes on Information Theory*, MIT 6.441, Spring 2016,
  [§26.1, Definition 26.1 and Theorem 26.1, (26.1), pp. 268–269](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf#page=268).
  The vanishing-error region $\mathcal C$ is the one in the proof in §26.3, pp. 272–274, and the
  recap in §27.1, p. 275. See §27.5, p. 278, for the multiplier channel.
