# Coefficientwise positivity of all free polynomial matrix moments is undecidable

Fix integers $d,s\ge 7$ and let $R=\mathbb Z\langle z_1,\ldots,z_d\rangle$ be the polynomial ring in $d$ noncommuting letters. No algorithm decides, on input $A\in\operatorname{Mat}_s(R)$, whether every word coefficient of $\operatorname{tr}(A^n)$ is nonnegative for every $n\ge 0$. The positivity set here is also the set of polynomials whose values on nonnegative integer matrices of every common size are entrywise nonnegative.

The problem remains undecidable when each entry of $A$ is a linear form: $A=\sum_{k=1}^{d} z_k A_k$ with $A_k\in\operatorname{Mat}_s(\mathbb Z)$.

## Depends on

- [The moment membership problem](moment-membership-problem.md)

## Proof depends on

- [Word coefficients of the moments of a linear matrix polynomial](word-coefficients-of-linear-matrix-moments.md)
- [Periodic diagonal matrix product density operators: the diagonal entries are word traces](../../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/periodic-diagonal-matrix-product-density-operators.md)
- [Undecidability of positivity for all lengths of a periodic diagonal matrix product density operator](../../../QuantumInformation/quantum-states-distances-and-entropy/tensor-network-states/positivity-of-translation-invariant-mpdos.md)
- [Free Pólya theorem for the equality of the two positivity sets](free-polya-theorem.md)

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, [*Positive moments forever: Undecidable and decidable cases*](https://doi.org/10.1016/j.laa.2025.05.015), Linear Algebra and its Applications 722 (2025), 255–275; [arXiv:2404.15053v2](https://arxiv.org/abs/2404.15053v2), §4.2, Theorems 22 and 24. The proof of Theorem 24 identifies the coefficients at length $n$ with traces of length-$n$ products of the $A_k$.
- G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García, [*Fundamental limitations in the purifications of tensor networks*](https://doi.org/10.1063/1.4954983), Journal of Mathematical Physics 57 (2016), 071902; [arXiv:1512.05709v2](https://arxiv.org/abs/1512.05709v2), equation (1), Problem 2 and Lemma 3 (seven integer matrices of size seven).
