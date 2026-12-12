# Kerenidis–de Wolf exponential lower bound for 2-query LDCs

Every binary locally decodable code with two queries has length exponential in the message length, proved by converting it into a quantum random access code with one quantum query.

**Theorem (Kerenidis–de Wolf, 2004).** Let $C : \{0,1\}^k \to \{0,1\}^n$ be a $(2, \delta, \epsilon)$-locally decodable code: for every $x \in \{0,1\}^k$, every $i \in [k]$ and every $y \in \{0,1\}^n$ with Hamming distance at most $\delta n$ from $C(x)$, a randomized decoder reading at most $2$ positions of $y$ outputs $x_i$ with probability at least $\tfrac12 + \epsilon$. Then

$$
n \ge 2^{c(\delta, \epsilon)\, k},
$$

where $c(\delta, \epsilon) > 0$ depends only on $\delta$ and $\epsilon$ (and is polynomial in them). This matches the Hadamard code up to the constant in the exponent.

## Expansion

First make the decoder smooth (each position queried with probability $O(1/(\delta n))$) and reduce to a decoder that queries a matching of disjoint pairs and outputs their parity. A two-query classical decoder of this form is simulated by a single quantum query to the superposition $\sum_j (-1)^{C(x)_j}|j\rangle$, giving a quantum random access code encoding $k$ bits in $\log_2 n$ qubits with constant bias. Nayak's bound for quantum random access codes then forces $\log_2 n = \Omega(k)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Smooth decoders and the reduction from error-tolerant to smooth local decoding.
- Quantum random access codes and Nayak's lower bound.

## Depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Katz–Trevisan: every locally decodable code is smooth](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/katz-trevisan-smoothing.md)

## Proof depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Katz–Trevisan: every locally decodable code is smooth](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/katz-trevisan-smoothing.md)
- [Katz–Trevisan length lower bound for q-query LDCs](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/katz-trevisan-ldc-length-lower-bound.md)
- [Local decoding of the Hadamard code](../../hadamard-code-local-decoding.md)

## Sources

- I. Kerenidis and R. de Wolf, "Exponential lower bound for 2-query locally decodable codes via a quantum argument", *Journal of Computer and System Sciences* 69(3) (2004), 395–420, [doi:10.1016/j.jcss.2004.04.007](https://doi.org/10.1016/j.jcss.2004.04.007) (main theorem).
