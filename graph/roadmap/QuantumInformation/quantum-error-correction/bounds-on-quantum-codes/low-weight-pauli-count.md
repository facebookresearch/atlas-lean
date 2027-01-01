# Number of Pauli tensors of weight less than a threshold

Let $n$ and $d$ be positive integers. Write $I_2$ for the identity on $\mathbb C^2$. On its standard basis $e_0,e_1$, define $Xe_b=e_{1-b}$ and $Ze_b=(-1)^b e_b$ for $b\in\{0,1\}$, and set $Y=iXZ$. Count the $n$-fold tensors with factors in $\{I_2,X,Y,Z\}$ once each, without additional scalar phases. The number of these tensors with Pauli weight less than $d$ is

$$\sum_{j=0}^{d-1}3^j\binom{n}{j},$$

where $\binom{n}{j}=0$ for $j>n$.

## Depends on

- [Weight of a Pauli operator](../distance-of-a-quantum-code/pauli-weight.md)

## Proof depends on

None.

## Sources

- D. Gottesman, An Introduction to Quantum Error Correction and Fault-Tolerant Quantum Computation, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557v1, Section 2.1, Table 1, and Section 2.2, equations (35)–(36) and the counting explanation following (35).
- D. Gottesman, Stabilizer Codes and Quantum Error Correction, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052v1, Section 7.1, equation (7.6).
