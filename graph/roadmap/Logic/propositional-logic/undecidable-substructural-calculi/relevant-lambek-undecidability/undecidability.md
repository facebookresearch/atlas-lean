# The Lambek calculus with a relevant modality is undecidable

**Theorem (Kanovich, Kuznetsov and Scedrov).** No algorithm decides, given a sequent of the [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md) ${!}\mathbf{L}^*$, whether it is derivable. The derivability problem is already undecidable for its fragment ${!}\mathbf{L}^*_{/}$ with only right division $/$ and the modality ${!}$.

## Proof sketch

Fix the finite rule set $\mathcal R_0$ giving an undecidable extension. The internalization theorem tests derivability of a sequent $\Pi\to A$ in that extension by asking whether ${!}\Gamma_{\mathcal B},\Pi\to A$ is derivable in the modal calculus for at least one subset $\mathcal B$ of $\mathcal G_{\mathcal R_0}$. There are only finitely many such tests. A decision procedure for the modal calculus would therefore decide the fixed extension. The right-division versions of the two steps give the one-division result.

## Depends on

- [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A fixed Buszkowski rule extension has undecidable derivability](fixed-extension-undecidability.md)
- [Internalizing Buszkowski rules with a relevant modality](internalizing-buszkowski-rules.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Searching a computable list with a computable test is computable](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/computable-list-any.md)

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §1, Theorem 1, p. 2, and §4, proof of Theorem 1, p. 13.
