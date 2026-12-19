# Ziegler's subfields of the reals with definable integers

For every prime number $q$, there exists a [subfield](../../../../Algebra/rings-and-fields/subfield.md) $K_q \subseteq \mathbb{R}$ such that:

1. the ring of integers $\mathbb{Z}$ is first-order definable with parameters in the ring structure $(K_q; +, -, \times, 0, 1)$;
2. for every intermediate field $K_q \subseteq H \subseteq \mathbb{R}$ that is finite over $K_q$, either $[H : K_q] = 1$ or $q \mid [H : K_q]$.

## Remarks

The source's claims beyond the statement above. Ziegler's Theorem 1 (Beeson translation, §1, p. 1) proves more generally that for any prime $q$, any countable structure $A$, and any field $L$ among $\widetilde{\mathbb{F}_p(t)}$ (with $p \neq q$), $\mathbb{C}$, $\mathbb{R}$, and $\mathbb{Q}_p$, there exists a subfield $K \subset L$ in which $A$ is interpretable with parameters and every finite intermediate field $K \subseteq H \subseteq L$ has degree $1$ or divisible by $q$, with $\mathbb{Z}$ definable in $K$ when $\operatorname{char}(L) = 0$ and $A = (\mathbb{Z}, +, \cdot)$ (see also Tyrrell, JSL 90(2), 2025, §2, Theorem 2.1, pp. 511-512; DPhil thesis, §3.1, Theorem 3.1.1 and Remark 3.1.2, pp. 40-41).

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Def Set](../../categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/def-set.md)

## Proof depends on

- [Extending a discrete valuation with ramification index coprime to a prime](extension-of-discrete-valuation-coprime-ramification.md)
- [Value-group-preserving valuation extension to a prime-degree radical extension](unramified-extension-of-valuation-to-radical-extension.md)
- [Dependent discrete valuations have the same valuation ring](dependent-discrete-valuations-coincide.md)
- [Weak approximation theorem for absolute values](weak-approximation-theorem-for-absolute-values.md)
- [Primitive element theorem for finite separable field extensions](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md)
- [The degree valuation at infinity](../../../../RingTheory/valuation-rings/valuation-at-infinity-of-a-rational-function/degree-valuation.md)
- [A valuation subring dominates any given local subring of a field](../../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/dominating-valuation-subring.md)

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509-532, 2025, doi:10.1017/jsl.2023.73, <https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/FD28F4C52FA9926B68BF4278DDEE2751/S0022481223000737a.pdf/finite_undecidability_in_nip_fields.pdf>: §2, Theorem 2.1, pp. 511-512 (citing M. Ziegler, *Einige unentscheidbare Körpertheorien*, *L'Enseignement Mathématique* (2) 28:269-280, 1982, Theorem, p. 270 (not read; unverified)).
- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023, <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: §3.1, Theorem 3.1.1 and Remark 3.1.2, pp. 40-41.
- M. Ziegler, "Some Undecidable Field Theories" (English translation by M. Beeson of *Einige unentscheidbare Körpertheorien*, *Logic and Algorithmic*, Monographies de L'Enseignement Mathématique 30, Geneva, 1982, pp. 381-392 (not read; unverified)), <https://www.michaelbeeson.com/research/papers/Ziegler.pdf>: §1, Theorem 1, p. 1, and §§2-5, pp. 3-8.
