# Kernels and cokernels of maps between coherent modules

If $R$ is a commutative ring with identity and $u:N\to M$ is $R$-linear with both $N$ and $M$ coherent, then $\ker u$ and $M/u(N)$ are coherent $R$-modules.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Coherent module over a commutative ring](coherent-module.md)

## Proof depends on

- [Maps from a finite module into a coherent module](finite-source.md)
- [Finitely generated submodules of a coherent module](finite-submodule.md)

## Expansion

The argument uses the kernel as a submodule of the coherent source, together with finiteness of this kernel. A local statement defining the kernel of a module map is still needed.

## Related results

- [Finite generation of the kernel of a map onto a finitely presented module](https://github.com/facebookresearch/atlas-lean/blob/7fcde7c1821a1ec7fff9c31749b392d644801751/graph/roadmap/Algebra/modules/finite-presentations-of-modules/relations-in-a-surjection-from-a-finite-module.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 05CW](https://stacks.math.columbia.edu/tag/05CW), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), part (3), with the deduction from parts (1) and (2).
