# Operator-norm distance between quantum gates

Let $U$ and $V$ be unitary matrices on $\mathbb C^d$, with $d\ge 1$. Their operator-norm distance is

$$
 d(U,V)=\|U-V\|_{\mathrm{op}}=\sup_{\|x\|_2=1}\|(U-V)x\|_2,
$$

where $\|x\|_2$ is the Euclidean norm. In the convention of Dawson and Nielsen, a sequence of gates with product $V$ is an $\varepsilon$-approximation to $U$, for $\varepsilon>0$, when $d(U,V)<\varepsilon$. The distance compares the matrices themselves, not their equivalence classes modulo global phase.

## Depends on

- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

None.

## Sources

- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev Algorithm*, [arXiv:quant-ph/0505030v2](https://arxiv.org/pdf/quant-ph/0505030v2), §2, p. 3, immediately after Definition 1 (distance and strict approximation convention).
- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), Chapter 4, Exercise 4 (operator norm and distance between matrices).
