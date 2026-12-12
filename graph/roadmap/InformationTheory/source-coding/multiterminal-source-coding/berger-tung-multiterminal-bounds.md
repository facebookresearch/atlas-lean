# Berger–Tung bounds for multiterminal source coding

For two correlated memoryless sources compressed separately and decoded jointly under distortion constraints, the Berger–Tung region with conditionally independent auxiliary descriptions is achievable, and the analogous region with weaker Markov conditions is an outer bound.

**Theorem (Berger–Tung, 1977–1978).** Let $(X_{1i}, X_{2i})$ be i.i.d. with law $P_{X_1X_2}$ on finite alphabets, with finite reconstruction alphabets $\hat{\mathcal{X}}_1, \hat{\mathcal{X}}_2$, bounded distortion measures $d_j : \mathcal{X}_j \times \hat{\mathcal{X}}_j \to [0, \infty)$ and distortion levels $D_1, D_2 \ge 0$. Encoder $j$ observes $X_j^n$ only and sends at rate $R_j$ (bits per symbol); one decoder outputs $\hat X_1^n, \hat X_2^n$, and $(R_1, R_2)$ is achievable if $\limsup_n E\,\frac1n \sum_i d_j(X_{ji}, \hat X_{ji}) \le D_j$ for $j = 1, 2$. Let $\mathcal{R}^*(D_1, D_2)$ be the closure of the set of achievable pairs. For a finite time-sharing variable $Q$, finite auxiliaries $(U_1, U_2)$ and functions $\hat{x}_j(u_1, u_2, q)$, let $\mathcal{R}(Q, U_1, U_2)$ be the set of $(R_1, R_2)$ with

$$
R_1 \ge I(X_1, X_2; U_1 \mid U_2, Q), \quad R_2 \ge I(X_1, X_2; U_2 \mid U_1, Q), \quad R_1 + R_2 \ge I(X_1, X_2; U_1, U_2 \mid Q),
$$

provided $E\, d_j(X_j, \hat{x}_j(U_1, U_2, Q)) \le D_j$ for $j = 1, 2$.

1. (Inner bound) $\mathcal{R}^*(D_1, D_2)$ contains $\mathcal{R}(Q, U_1, U_2)$ for every joint law of the form $p(q)\,p(x_1, x_2)\,p(u_1 \mid x_1, q)\,p(u_2 \mid x_2, q)$ (so $U_1 - (X_1, Q) - (X_2, Q) - U_2$; here $I(X_1, X_2; U_1 \mid U_2, Q) = I(X_1; U_1 \mid U_2, Q)$).
2. (Outer bound) $\mathcal{R}^*(D_1, D_2)$ is contained in the union of $\mathcal{R}(Q, U_1, U_2)$ over joint laws $p(q)\,p(x_1, x_2)\,p(u_1, u_2 \mid x_1, x_2, q)$, with $Q$ independent of $(X_1, X_2)$, under which $U_1 - (X_1, Q) - X_2$ and $X_1 - (X_2, Q) - U_2$ are Markov chains.

## Expansion

The inner bound uses, for each $q$, independent covering codebooks at the two encoders followed by Slepian–Wolf style binning of the codeword indices; the Markov lemma guarantees that the two chosen codewords are jointly typical with each other and with the sources, and time sharing over $Q$ convexifies the region. For the outer bound, take $Q$ uniform on $[n]$ and independent of everything else, $U_{1i} = (M_1, X_1^{i-1}, X_2^{i-1})$ and $U_{2i} = (M_2, X_1^{i-1}, X_2^{i-1})$. Since $M_1$ is a function of $X_1^n$ and the pairs are i.i.d., $U_{1i} - X_{1i} - X_{2i}$ and $X_{1i} - X_{2i} - U_{2i}$ are Markov chains. The rate bounds follow from $nR_1 \ge H(M_1 \mid M_2) \ge I(X_1^n, X_2^n; M_1 \mid M_2)$ and its counterparts by the chain rule, and the distortion constraints hold because the reconstructions are functions of $(M_1, M_2)$, hence of $(U_{1i}, U_{2i})$. The two bounds differ only in the Markov conditions, and in general they do not coincide.

Key unstated prerequisites needed before this node is ready for formalization:

- Covering, binning and the Markov lemma for distributed lossy compression.
- The single-letterization of the converse with the identifications $U_{ji} = (M_j, X_1^{i-1}, X_2^{i-1})$ and a uniform time-sharing variable.
- The difference between the long Markov chain of the inner bound and the two short chains of the outer bound.

## Depends on

- [Slepian–Wolf theorem](../slepianwolf-theorem.md)
- [Achievability of the rate-distortion function](../achievability-of-the-rate-distortion-function.md)

## Proof depends on

- [Slepian–Wolf theorem](../slepianwolf-theorem.md)
- [Achievability of the rate-distortion function](../achievability-of-the-rate-distortion-function.md)
- [Covering lemma](../covering-lemma.md)
- [Joint typicality (finite iid)](../joint-typicality.md)

## Sources

- S.-Y. Tung, *Multiterminal Source Coding*, Ph.D. thesis, Cornell University (1978); bibliographic abstract in *IEEE Transactions on Information Theory* 24(6) (1978), 787, [doi:10.1109/TIT.1978.1055976](https://doi.org/10.1109/TIT.1978.1055976).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press (2011), [doi:10.1017/CBO9781139030687](https://doi.org/10.1017/CBO9781139030687) (Chapter 12, the Berger–Tung inner bound and the Berger–Tung outer bound theorems, in the forms stated above).
