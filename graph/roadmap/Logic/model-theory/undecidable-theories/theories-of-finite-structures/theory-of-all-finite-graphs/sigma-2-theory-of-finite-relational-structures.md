# The ∃∀-theory of finite structures in a finite relational language is hereditarily undecidable

Let $L$ be the finite relational language with equality of [relational coding of 3-register machine computations](three-register-machine-relational-coding.md), and let $\text{F-}L\text{-Structures}$ be the class of all finite nonempty $L$-structures. Under a Gödel numbering of $L$-sentences computable in both directions (as in [relational coding sentences separate output-0 and output-1 inputs](register-machine-coding-separates-outputs.md)), the $\Sigma_2$-theory $\Sigma_2\text{-}\mathrm{Th}(\text{F-}L\text{-Structures})$ is [hereditarily undecidable](../../hereditarily-undecidable.md) in Nies's sense ([hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)): every set $X$ of $L$-sentences satisfying

$$
L\text{-Valid} \cap \Sigma_2\text{-}\mathrm{Th}(\text{F-}L\text{-Structures}) \subseteq X \subseteq \Sigma_2\text{-}\mathrm{Th}(\text{F-}L\text{-Structures})
$$

is undecidable, that is, the set of codes of members of $X$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (ignoring non-codes).

## Remarks

The source's claims beyond the statement above. Nies states Theorem 2.1 existentially: there exists a finite relational language $L$ with equality such that the $\Sigma_2$-theory of the class of finite $L$-structures is hereditarily undecidable (p. 11). The page names the explicit 22-symbol language $L$ constructed in his proof (p. 12) and adds the explicit sentence coding and multi-stack machine reading of decidability. In the course of the proof, Nies also observes that $\Sigma_2\text{-}\mathrm{Th}(L\text{-Structures}) = L\text{-Valid} \cap \Sigma_2$ is undecidable (pp. 12–13), and in Remark (1) states that a similar proof shows that for some language $L$ with finitely many function symbols and equality, $\Sigma_1\text{-}\mathrm{Th}(L)$ is hereditarily undecidable (p. 15). Remark (2) notes that one cannot avoid nonstandard models satisfying the stepwise-computation axiom $\gamma_k$ together with the halting sentence $\text{0-Stop}$ when $M(k) \neq 0$, because otherwise $\{k : M(k) = 0\}$ would have a recursively enumerable complement and would be decidable (p. 15).

## Depends on

- [Relational coding of 3-register machine computations](three-register-machine-relational-coding.md)
- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Hereditarily Undecidable](../../hereditarily-undecidable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A 3-register machine with recursively inseparable output-0 and output-1 sets](three-register-machine-with-inseparable-outputs.md)
- [Relational coding sentences separate output-0 and output-1 inputs](register-machine-coding-separates-outputs.md)
- [Map](../../map.md)
- [Hereditary iff inseparable](../../hereditary-iff-inseparable.md)

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 1, pp. 10–11; Section 2, Theorem 2.1 and its proof, pp. 11–15.
