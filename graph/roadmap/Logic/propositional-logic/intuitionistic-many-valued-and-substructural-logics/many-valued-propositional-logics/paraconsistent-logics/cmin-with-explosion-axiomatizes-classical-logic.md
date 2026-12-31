# Cmin with the explosion schema is sound and complete for classical propositional logic

**Theorem (Carnielli and Marcos).** Let $\mathrm{C_{min}}+(\mathrm{tPS})$ be the Hilbert calculus over $\mathrm{For}$ whose axioms are those of the [Hilbert calculus Cmin](the-hilbert-calculus-cmin.md) together with all instances, for formulas $A$ and $B$ of $\mathrm{For}$, of the schema

$$
(\mathrm{tPS})\qquad A\to(\neg A\to B),
$$

with modus ponens as its only rule, and write $\Gamma\vdash A$ when there is a derivation of $A$ from $\Gamma$ in it, as for $\mathrm{C_{min}}$. For a set $\Gamma$ of formulas and a formula $A$ of $\mathrm{For}$, write $\Gamma\models_{\mathrm{CPL}}A$ when every assignment of the truth values true and false to the propositional variables under which every member of $\Gamma$ is true also makes $A$ true, each formula being evaluated by the classical truth tables of $\neg$, $\wedge$, $\vee$ and $\to$, as on the page [Eval](../../../../proof-theory/soundness-of-the-propositional-sequent-calculus/eval.md). Then, for every set $\Gamma$ of formulas and every formula $A$ of $\mathrm{For}$,

$$
\Gamma\vdash A\iff\Gamma\models_{\mathrm{CPL}}A .
$$

## Remarks

The source states without a proof, citing it as well known, that (Min1)–(Min11), (tPS) and modus ponens axiomatize classical propositional logic soundly and completely; it writes CPL for that logic (§3.1, Theorem 3.9, p. 50 of the copy read). The source gives CPL no semantics; the page reads CPL as consequence under the two-valued truth tables, the reading under which the 2007 chapter uses the completeness of classical logic as established (proof of Theorem 74, p. 51). The page reads soundness and completeness for consequence from arbitrary sets of premises, since the source takes a logic to be a consequence relation between sets of formulas and formulas (§2, p. 31). Carnielli, Coniglio and Marcos (2007) present CPL in the same way, also without a proof: positive classical logic is axiomatized by (Ax1)–(Ax9), which are (Min1)–(Min9), and modus ponens, and CPL extends it by two axioms for negation, (Ax10) $\alpha\vee\neg\alpha$ and the explosion law $\alpha\to(\neg\alpha\to\beta)$ (Remark 29, p. 25).

The source's claims beyond the statement above. In this axiomatization (Min11) can be derived from the other axioms, and (Min9) is redundant as well (p. 50).

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [Eval](../../../../proof-theory/soundness-of-the-propositional-sequent-calculus/eval.md)

## Proof depends on

- [Back translation with a definable contradiction for Cmin](back-translation-with-a-definable-contradiction-for-cmin.md), for both directions of the equivalence
- [Truth-table evaluation](../../../propositional-natural-deduction/eval-bool.md)
- [Truth value of a negation](../../../propositional-natural-deduction/eval-bool-neg.md)
- [Double-negation elimination is true when falsum is false](../../../propositional-natural-deduction/eval-bool-of-mem-cpl.md)
- [Soundness and completeness for classical theories, with ⊥ false](../../../propositional-natural-deduction/derivable-in-iff-forall-eval-bool.md)

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), reproduced as Chapter 1 of J. Marcos's doctoral thesis and paginated 15–108 there, §3.1, p. 50 (Theorem 3.9 and the remark after it), and §2, p. 31 (logics as consequence relations).
- W. Carnielli, M. E. Coniglio and J. Marcos, "Logics of formal inconsistency", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 14, Springer, 2007, pp. 1–93, doi:[10.1007/978-1-4020-6324-4_1](https://doi.org/10.1007/978-1-4020-6324-4_1); authors' preprint [source text](https://sqigmath.tecnico.ulisboa.pt/pub/MarcosJ/03-CCM-lfi.pdf), paginated 1–93, Remark 29, p. 25 (CPL as positive classical logic with (Ax10) and the explosion law), Definition 28, p. 24 (the axioms (Ax1)–(Ax11)), and the proof of Theorem 74, p. 51 (the completeness of classical logic for the truth tables, used as established).
