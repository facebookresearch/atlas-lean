# Channel coding

Reliable transmission over noisy channels. For a discrete memoryless channel $W$, Shannon's noisy-channel coding theorem identifies the largest rate of reliable communication with the capacity $C = \max_{P_X} I(X; Y)$: rates below $C$ are achievable with vanishing error probability, Fano's inequality gives the weak converse, and the strong converse shows that above $C$ the error probability tends to one. Gallager's
random coding bound makes achievability quantitative: averaged over random codes, the error
probability is at most $(M - 1)^\rho e^{-N E_0(\rho, p)}$, and the exponent is positive at every
rate below the mutual information.

A deletion channel hides the positions of missing bits. For independent binary deletions with
probability $0<d<1$, Cheraghchi and Ribeiro's [survey](https://arxiv.org/pdf/1910.07199v2)
(§1, p. 1; §3, p. 8, the bound via the Poisson-repeat channel) gives two benchmarks in bits
per input bit: $0.1185(1-d)\le C(d)\le 1-d$. The upper bound comes from removing the markers
from an erasure channel's output. The deletion-channel pages below distinguish coding rates
from finite-block information maxima.

- [Gaussian MIMO channel](gaussian-mimo-channel/README.md)
- [Mutual-information capacity of finite symmetric channels](mutual-information-capacity-of-finite-symmetric/README.md)
- [Shannon's channel coding theorem](shannon-s-channel-coding-theorem/README.md)
- [Two-user discrete memoryless multiple-access channels](two-user-discrete-memoryless-multiple-access-cha/README.md)
- [Random coding bound and Gallager's exponent](random-coding-bound-and-gallager-s-exponent/README.md)
- [Codes for one use of a binary deletion block](binary-deletion-block-code.md)
- [Achievable rates for independent binary deletions](binary-deletion-achievable-rate.md)
- [Operational capacity of the binary deletion channel](binary-deletion-operational-capacity.md)
- [Finite-block mutual information for binary deletions](binary-deletion-block-information.md)
- [From finite blocks to capacity under binary deletions](binary-deletion-finite-block-bounds.md)
- [Open question: exact rates for the binary deletion channel](binary-deletion-exact-capacity-question.md)
- [Capacity region of the two-receiver broadcast channel](capacity-region-of-the-two-receiver-broadcast-channel.md)
- [Two-user discrete memoryless multiple-access channel and its capacity region](two-user-discrete-memoryless-multiple-access-channel-and-its.md)
- [Maximum mutual information of weakly symmetric channels](capacity-of-bsc-bec-and-symmetric-channels.md)
- [Differential entropy and Gaussian maximum entropy](differential-entropy-and-gaussian-maximum-entropy.md)
- [Law of large numbers for information density](law-of-large-numbers-for-information-density.md)
- [Single-letter capacity region of the two-user multiple-access channel](remaining-clauses-of-two-user-discrete-memoryless-mac-and-ac.md)
- [Time-sharing convexity of the MAC achievable region](time-sharing-convexity-of-the-mac-achievable-region.md)
- [One-shot achievability bounds](one-shot-achievability-bounds/README.md)
- [Polar transform: channel combining/splitting conservation](polar-transform-channel-combining-splitting-conservation.md)
- [Scalar Gaussian channel](scalar-gaussian-channel/README.md)

- [Classical capacity of the generalized amplitude-damping channel](generalized-amplitude-damping-capacity.md)
- [Trace reconstruction](trace-reconstruction/README.md)

- [Generalized amplitude-damping Kraus channel and finite codes](generalized-amplitude-damping-model.md)
- [Polar Codes: Polarization Speed and Scaling Exponents](polarization-speed-and-scaling-exponents/README.md)
- [Binary polar transform](binary-polar-transform/README.md)
- [Binary symmetric channel capacity computation](binary-symmetric-channel-capacity-computation/README.md)
- [Nearest-codeword decoding](nearest-codeword-decoding/README.md)
- [Computability of channel capacity](computability-of-channel-capacity/README.md)
- [Network coding solvability](network-coding-solvability/README.md)
