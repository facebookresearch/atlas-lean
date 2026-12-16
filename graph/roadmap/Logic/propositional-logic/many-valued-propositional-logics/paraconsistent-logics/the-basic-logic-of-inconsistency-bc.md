# The basic logic of (in)consistency bC

Extend the language of the [Hilbert calculus Cmin](the-hilbert-calculus-cmin.md) by a unary connective $\circ$, and let $\mathrm{For}^{\circ}$ be the set of formulas built from the same propositional variables with $\wedge$, $\vee$, $\to$, $\neg$ and $\circ$; a formula $\circ A$ is read as saying that $A$ is consistent. The *basic logic of (in)consistency* $\mathrm{bC}$ is the Hilbert calculus over $\mathrm{For}^{\circ}$ whose axioms are all instances, for formulas $A$, $B$ and $C$ of $\mathrm{For}^{\circ}$, of the schemas (Min1)–(Min11) of $\mathrm{C_{min}}$ and of the schema

$$
(\mathrm{bc1})\qquad \circ A\to(A\to(\neg A\to B)),
$$

with modus ponens as its only rule. For a set $\Gamma$ of formulas and a formula $A$ of $\mathrm{For}^{\circ}$, $\Gamma\vdash_{\mathrm{bC}}A$ means that there is a derivation of $A$ from $\Gamma$ with these axioms: a finite sequence of formulas that ends with $A$ and in which each formula is a member of $\Gamma$, an axiom of $\mathrm{bC}$, or follows by modus ponens from two earlier formulas of the sequence.

## Remarks

Carnielli and Marcos extend the language of $\mathrm{C_{min}}$ by $\circ$, add (bc1) to $\mathrm{C_{min}}$ in the form of the rule $\circ A, A, \neg A\vdash_{\mathrm{bC}}B$, and call the logic characterized by (Min1)–(Min11), (bc1) and modus ponens the basic logic of (in)consistency, bC (§3.2, p. 50 of the copy read); after the deduction metatheorem they announce that they will write axioms as axiomatic inference rules (§3.1, p. 48). The errata to the paper in J. Marcos's thesis replace this rule by the axiom $\vdash\circ A\to(A\to(\neg A\to B))$ (p. 110), and explain that, with the rule as a primitive rule of inference, the deduction metatheorem can fail, and that every logic of the paper introduced by a new rule should have been defined by the corresponding implicational axiom (pp. 109–110). Carnielli, Coniglio and Marcos (2007) define bC as their logic mbC with the axiom $\neg\neg\alpha\to\alpha$ added, where mbC is axiomatized by (Ax1)–(Ax10), which are (Min1)–(Min10), and the axiom schema (bc1) $\circ\alpha\to(\alpha\to(\neg\alpha\to\beta))$, with modus ponens, over the language with $\circ$ (Definitions 42 and 100, pp. 31 and 62). The page takes (bc1) as an axiom schema, as the errata and the Handbook chapter do.

The source's claims beyond the statement above, in paraphrase: by (bc1), bC is a logic of formal inconsistency, and indeed a C-system based on CPL, in the sense of the page [Paraconsistent logics and logics of formal inconsistency](paraconsistent-logic-and-logics-of-formal-inconsistency.md) (p. 50).

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), reproduced as Chapter 1 of J. Marcos's doctoral thesis and paginated 15–108 there, §3.2, p. 50 (the connective $\circ$, the rule (bc1) and the logic bC), and §3.1, p. 48 (axioms written as axiomatic inference rules).
- J. Marcos, *Logics of Formal Inconsistency*, doctoral thesis, IFCH, Universidade Estadual de Campinas, and Instituto Superior Técnico, Universidade Técnica de Lisboa, 2005, *Errata to the paper 'A taxonomy of C-systems', and more* (last updated February 2005), pp. 109–118, [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/13.pdf), the opening entry, on the deduction metatheorem, and the entry for page 50, (bc1), pp. 109–110.
- W. Carnielli, M. E. Coniglio and J. Marcos, "Logics of formal inconsistency", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 14, Springer, 2007, pp. 1–93, doi:[10.1007/978-1-4020-6324-4_1](https://doi.org/10.1007/978-1-4020-6324-4_1); authors' preprint [source text](https://sqigmath.tecnico.ulisboa.pt/pub/MarcosJ/03-CCM-lfi.pdf), paginated 1–93, Definitions 28, 42 and 100, pp. 24, 31 and 62 (the axioms (Ax1)–(Ax11), mbC with the axiom (bc1), and bC).
