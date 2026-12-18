# Global Jacquet–Langlands correspondence between inner forms of GLₙ

For a central division algebra $D$ of degree $n$ over a number field $K$, there is a global Jacquet–Langlands correspondence from automorphic representations of $D^\times(\mathbb{A}_K)$ to automorphic representations of $\mathrm{GL}_n(\mathbb{A}_K)$.

Let $K$ be a number field and let $D$ be a central division algebra of degree $n \ge 2$ over $K$ (more generally, $G' = \mathrm{GL}_m(D')$ with $m d' = n$). Let $S_D$ be the finite nonempty set of places of $K$ at which $D_v = D \otimes_K K_v$ is not split (i.e. $D_v \not\cong M_n(K_v)$); for every $v \notin S_D$, fix an isomorphism $D_v^\times \cong \mathrm{GL}_n(K_v)$.

**Theorem (Global Jacquet–Langlands correspondence: Jacquet–Langlands for $n = 2$; Badulescu for general $n$).** There is a global Jacquet–Langlands correspondence from the automorphic representations of $D^\times(\mathbb{A}_K)$ to those of $\mathrm{GL}_n(\mathbb{A}_K)$.

## Expansion

1. **Transfer of test functions.** The matching definition specifies equality on matching regular semisimple classes and vanishing on nonmatching split-side regular classes. Prove the existence of matching functions and justify that the functions used suffice for the comparison. At a place where the local inner form is a division group, the matching classes on the split side are regular elliptic. A nonsplit completion of a global division algebra can instead have matrix rank greater than one; there the vanishing condition concerns nonmatching classes, not all non-elliptic classes.
2. **Trace formula comparison.** The block Levi determinant accounts for which split-side Weyl terms can contribute. Establish the comparison of the trace formula for the division group, compact modulo center on the automorphic quotient, with the split trace formula on matching functions. For higher-rank inner forms, account for proper Levi terms and the passage to the discrete spectral contributions on both sides.
3. **Spectral isolation.** Use the existing strong multiplicity-one result for the split group together with variation of the Hecke operators at split places to isolate individual global representations in the compared spectral distributions. Strong multiplicity one alone does not perform this isolation.
4. **Local–global compatibility and inner-form multiplicity one.** Local character compatibility defines the nonvanishing condition on the split side. Establish the local character transfer used in the comparison, deduce that the transfer of the matched split component is the prescribed inner-form component at every nonsplit place, and prove multiplicity one in the inner-form discrete spectrum. Use the extended local transfer where classical square-integrable transfer does not apply.
5. **Residual representations.** The existing Mœglin–Waldspurger classification describes the split discrete spectrum. Determine which residual Speh representations satisfy compatibility at every nonsplit place and prove that they are in the global image exactly under that condition. In higher matrix rank, distinguish the residual and cuspidal parts on the inner-form side rather than assuming that a residual split image has a residual preimage.

Badulescu’s Theorem 5.1 treats the discrete spectrum and assumes the inner form is split at every archimedean place. Nonsplit archimedean places require a separate argument. A correspondence for arbitrary automorphic representations of general inner forms cannot be inferred from the discrete-spectrum theorem; §5.3 gives counterexamples to such an extension even in the unitary setting.

## Depends on

- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for restricted tensor-product decompositions of global representations
- [Strong multiplicity one for GLₙ](../automorphic-representations-of-gl-n/strong-multiplicity-one-for-gl-n.md), for strong multiplicity one on $\mathrm{GL}_n$
- [Mœglin–Waldspurger classification of the discrete spectrum of GLₙ](../automorphic-representations-of-gl-n/moeglin-waldspurger-classification-of-the-discrete-spectrum.md), for the Mœglin–Waldspurger description of the discrete spectrum of $\mathrm{GL}_n$

## Proof depends on


- [Strong multiplicity one for GLₙ](../automorphic-representations-of-gl-n/strong-multiplicity-one-for-gl-n.md), for separating global representations using Hecke eigenvalues outside $S_D$
- [Mœglin–Waldspurger classification of the discrete spectrum of GLₙ](../automorphic-representations-of-gl-n/moeglin-waldspurger-classification-of-the-discrete-spectrum.md), for classifying the discrete-spectrum image on $\mathrm{GL}_n(\mathbb{A}_K)$
- [Matching test functions for general linear inner forms](matching-inner-form-test-functions.md)
- [Local character compatibility with a general linear inner form](local-inner-form-character-compatibility.md)
- [Weyl determinant for a block Levi subgroup of GLₙ](block-levi-weyl-determinant.md)

## Sources

- P. Sarnak, "Notes on the generalized Ramanujan conjectures", in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS, 2005, 659–685, §2.
- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970, Chapter III, §16, Theorem 16.1 ([DOI](https://doi.org/10.1007/BFb0058988)).
- A. I. Badulescu, "Global Jacquet–Langlands correspondence, multiplicity one and classification of automorphic representations", Invent. Math. 172 (2008), 383–438, Theorem 5.1 ([DOI](https://doi.org/10.1007/s00222-007-0104-8)).
- S. S. Gelbart, *Automorphic Forms on Adele Groups*, Princeton University Press, 1975, Chapter 10, Theorem 10.5 ([DOI](https://doi.org/10.1515/9781400881611)).
