# Certificates for a gate approximant

For a target gate $U$ given by a finite description, a positive rational accuracy $\varepsilon$, and a proposed matrix $A$ with entries in $\mathbb Q(i)$, what finite data certify both exact unitarity and the claimed accuracy? Specify a certificate format and a checker. Acceptance must imply both $A^*A=I$ and $\|A-U\|_{\mathrm{op}}\le\varepsilon$, where $A^*$ is the conjugate transpose. Give a way for the generator to produce an accepted certificate for each matrix it returns. A certificate for the rational matrix identity alone does not certify the comparison with the target.

## Depends on

- [Constructing an encoded gate approximant](encoded-gate-approximant.md)
- [Operator-norm distance between quantum gates](operator-norm-gate-distance.md)

## Proof depends on

- [Certified rational approximation of the target constants](../certified-rational-approximation-of-cos-sin-and-1-sqrt-2.md)
- [Snapping approximate values to exact Gaussian-rational unitaries](../snapping-approximate-values-to-exact-gaussian-rational-unita.md)

## Sources

- [Encoded gate well-formedness](https://github.com/facebookresearch/atlas-lean/blob/0a3262c2d5f999b89429855d34fcad5fc42e3f49/CSLibExt/Computability/Complexity/Classes.lean#L1166-L1176) (the exact matrix identity).
- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev Algorithm*, [arXiv:quant-ph/0505030v2](https://arxiv.org/pdf/quant-ph/0505030v2), §2, p. 3 (the metric for the accuracy check).
