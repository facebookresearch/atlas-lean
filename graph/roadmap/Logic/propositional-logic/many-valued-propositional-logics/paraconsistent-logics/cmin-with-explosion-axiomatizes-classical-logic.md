# Cmin with the explosion schema is sound and complete for classical propositional logic

**Theorem (Carnielli and Marcos).** Let $\mathrm{C_{min}}+(\mathrm{tPS})$ be the Hilbert calculus over $\mathrm{For}$ whose axioms are those of the [Hilbert calculus Cmin](the-hilbert-calculus-cmin.md) together with all instances, for formulas $A$ and $B$ of $\mathrm{For}$, of the schema

$$
(\mathrm{tPS})\qquad A\to(\neg A\to B),
$$

with modus ponens as its only rule, and write $\Gamma\vdash A$ when there is a derivation of $A$ from $\Gamma$ in it, as for $\mathrm{C_{min}}$. For a set $\Gamma$ of formulas and a formula $A$ of $\mathrm{For}$, write $\Gamma\models_{\mathrm{CPL}}A$ when every assignment of the truth values true and false to the propositional variables under which every member of $\Gamma$ is true also makes $A$ true, each formula being evaluated by the classical truth tables of $\neg$, $\wedge$, $\vee$ and $\to$, as on the page [Eval](../../../proof-theory/soundness-of-the-propositional-sequent-calculus/eval.md). Then, for every set $\Gamma$ of formulas and every formula $A$ of $\mathrm{For}$,

$$
\Gamma\vdash A\iff\Gamma\models_{\mathrm{CPL}}A .
$$

## Remarks

The source states, as a well-known fact and without a proof, that (Min1)–(Min11) together with (tPS) and modus ponens give a sound and complete axiomatization of classical propositional logic, which it denotes CPL (§3.1, Theorem 3.9, p. 50 of the copy read). The source gives CPL no semantics; the page reads CPL as consequence under the two-valued truth tables, the reading under which the 2007 chapter uses the completeness of classical logic as established (proof of Theorem 74, p. 51). The page reads soundness and completeness for consequence from arbitrary sets of premises, since the source takes a logic to be a consequence relation between sets of formulas and formulas (§2, p. 31). Carnielli, Coniglio and Marcos (2007) present CPL in the same way, also without a proof: positive classical logic is axiomatized by (Ax1)–(Ax9), which are (Min1)–(Min9), and modus ponens, and CPL extends it by two axioms for negation, (Ax10) $\alpha\vee\neg\alpha$ and the explosion law $\alpha\to(\neg\alpha\to\beta)$ (Remark 29, p. 25).

The source's claims beyond the statement above, in paraphrase: in this axiomatization (Min11) can be derived from the other axioms, and (Min9) is redundant as well (p. 50).

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [Eval](../../../proof-theory/soundness-of-the-propositional-sequent-calculus/eval.md)

## Proof depends on

None.

## Expansion

Both sources state the theorem without a proof: the 2002 paper as a well-known fact (Theorem 3.9, p. 50), and the 2007 chapter as its presentation of CPL (Remark 29, p. 25), using the completeness of classical logic as established (p. 51). The missing prerequisite is a proof of soundness and completeness of $\mathrm{C_{min}}+(\mathrm{tPS})$ for truth-table consequence from arbitrary sets of premises. A good expansion cites a settled source that proves it, either for this axiom set or for an equivalent calculus together with a page that derives the axioms of each calculus in the other, and gives each step of that proof a page. Leads:

- the completeness for the truth tables of the propositional calculus of S. C. Kleene, *Introduction to Metamathematics* (1952), with derivations of each calculus's axioms in the other (not read for this expansion);
- the completeness proofs by valuations in Chapter 2 of W. Carnielli and M. E. Coniglio, *Paraconsistent Logic: Consistency, Contradiction and Negation* (Springer, 2016), not read for this expansion;
- the pages [Strong completeness of classical propositional natural deduction](../../propositional-natural-deduction/derivable-in-of-forall-eval-bool.md), [Soundness and completeness for classical theories, with ⊥ false](../../propositional-natural-deduction/derivable-in-iff-forall-eval-bool.md) and [Compactness](../../propositional-natural-deduction/bool-satisfiable-iff-forall-finset.md), for natural deduction in the language with a falsum atom, which serve only through a translation of $\mathrm{For}$ into that language and a simulation of natural-deduction derivations in $\mathrm{C_{min}}+(\mathrm{tPS})$, which needs the deduction metatheorem (Theorem 3.1, p. 48); no source read states that translation.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), reproduced as Chapter 1 of J. Marcos's doctoral thesis and paginated 15–108 there, §3.1, p. 50 (Theorem 3.9 and the remark after it), and §2, p. 31 (logics as consequence relations).
- W. Carnielli, M. E. Coniglio and J. Marcos, "Logics of formal inconsistency", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 14, Springer, 2007, pp. 1–93, doi:[10.1007/978-1-4020-6324-4_1](https://doi.org/10.1007/978-1-4020-6324-4_1); authors' preprint [source text](https://sqigmath.tecnico.ulisboa.pt/pub/MarcosJ/03-CCM-lfi.pdf), paginated 1–93, Remark 29, p. 25 (CPL as positive classical logic with (Ax10) and the explosion law), Definition 28, p. 24 (the axioms (Ax1)–(Ax11)), and the proof of Theorem 74, p. 51 (the completeness of classical logic for the truth tables, used as established).
