# A finite relational language with hereditarily undecidable Σ₂ finite theory

There exists a finite relational first-order language $L$ with equality such that $\Sigma_2\text{-}\mathrm{Th}(\mathrm{F\text{-}LStructures})$, the set of $\Sigma_2$ sentences (of the form $\exists \cdots \exists\, \forall \cdots \forall\, \psi$ with $\psi$ quantifier-free, as on [hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)) true in all finite nonempty $L$-structures, is [hereditarily undecidable](../../hereditarily-undecidable.md) in Nies's sense: every set $X$ of $L$-sentences with

$$
L\text{-Valid} \cap \Sigma_2\text{-}\mathrm{Th}(\mathrm{F\text{-}LStructures}) \subseteq X \subseteq \Sigma_2\text{-}\mathrm{Th}(\mathrm{F\text{-}LStructures})
$$

is undecidable (with respect to a fixed finite-alphabet sentence coding).

## Remarks

The source's claims beyond the statement above. In the course of the proof, Nies also observes that $\Sigma_2\text{-}\mathrm{Th}(\mathrm{LStructures}) = L\text{-Valid} \cap \Sigma_2$ is undecidable (pp. 12–13), and in Remark (1) states that a similar proof shows that for some language $L$ with finitely many function symbols and equality, $\Sigma_1\text{-}\mathrm{Th}(L)$ is hereditarily undecidable (p. 15). Remark (2) notes that one cannot avoid nonstandard models satisfying the stepwise-computation axiom $\gamma_k$ together with the halting sentence $0\text{-Stop}$ when $M(k) \neq 0$, because otherwise $\{k : M(k) = 0\}$ would have a recursively enumerable complement and would be decidable (p. 15).

## Depends on

- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Hereditarily Undecidable](../../hereditarily-undecidable.md)

## Proof depends on

- [A three-register machine with recursively inseparable output sets](three-register-machine-with-recursively-inseparable-outputs.md)
- [Hereditary iff inseparable](../../hereditary-iff-inseparable.md)
- [Map](../../map.md)

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the published PDF posted by the author at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 1, pp. 8, 10–11, and Section 2, Theorem 2.1 with its proof and Remarks, pp. 11–15.
