# Negated theorems, conservativity over Cmin and failed classical rules in bC

Carnielli and Marcos state the following results about the [basic logic of (in)consistency bC](the-basic-logic-of-inconsistency-bc.md) and the [Hilbert calculus Cmin](the-hilbert-calculus-cmin.md) in §3.2 and §3.3 of the paper cited below, at the pages given of the copy read. This page reports them as the source's statements and is a node still to expand.

1. **Negated theorems (Theorem 3.10, p. 50).** bC has theorems of the form $\neg A$, among them $\neg C$ for every bottom particle $C$ of bC, in the sense of the page [Paraconsistent logics and logics of formal inconsistency](paraconsistent-logic-and-logics-of-formal-inconsistency.md), and it has distinct formulas $\neg A$ and $\neg B$ that it proves equivalent. bC proves no formula $\circ A$.
2. **Conservativity over $\mathrm{C_{min}}$ (Theorem 3.12, p. 51).** bC extends $\mathrm{C_{min}}$ conservatively, in the sense of the paper's §2 (pp. 31–32): for every set $\Gamma\subseteq\mathrm{For}$ and every formula $A\in\mathrm{For}$, where $\mathrm{For}$ is the set of formulas without $\circ$, $\Gamma\vdash_{\mathrm{bC}}A$ if and only if $\Gamma\vdash_{\mathrm{C_{min}}}A$. The errata to the paper (pp. 115–116) say that the printed proof is too quick, since a derivation of a formula without $\circ$ might avoid (bc1) and still pass through formulas with $\circ$, and they propose a semantic proof instead, comparing the decision procedures of the two logics on formulas without $\circ$. The theorem is therefore the source's claim; its printed proof does not settle it.
3. **Classical rules that fail in bC (Theorem 3.18, pp. 53–54).** For all formulas $A$ and $B$ of $\mathrm{For}^{\circ}$, (i) $(\neg A\to B)\vdash_{\mathrm{bC}}(A\vee B)$. Each of the following eleven rules fails in bC for some formulas $A$ and $B$:
    - (ii) $(A\vee B)\vdash(\neg A\to B)$;
    - (iii) $\neg(\neg A\to B)\vdash\neg(A\vee B)$;
    - (iv) $\neg(A\vee B)\vdash\neg(\neg A\to B)$;
    - (v) $(A\to B)\vdash\neg(A\wedge\neg B)$;
    - (vi) $\neg(A\wedge\neg B)\vdash(A\to B)$;
    - (vii) $\neg(A\to B)\vdash(A\wedge\neg B)$;
    - (viii) $(A\wedge\neg B)\vdash\neg(A\to B)$;
    - (ix) $\neg(A\wedge B)\vdash(\neg A\vee\neg B)$;
    - (x) $(\neg A\vee\neg B)\vdash\neg(A\wedge B)$;
    - (xi) $\neg(\neg A\vee\neg B)\vdash(A\wedge B)$;
    - (xii) $(A\wedge B)\vdash\neg(\neg A\vee\neg B)$.

    After the proof, the source adds without a proof that the three-valued logic LFI1 of the page [The three-valued paraconsistent logics Pac, LP and LFI1](three-valued-paraconsistent-logic-pac-and-lp.md) is an extension of bC in which every one of the twelve rules holds except (ii) and (vi) (p. 54).
4. **Contraposition (Theorem 3.20, p. 54).** In no paraconsistent extension of bC does the rule $(A\to B)\vdash(\neg B\to\neg A)$ hold for all formulas $A$ and $B$; extensions are those of the paper's §2 (pp. 31–32). The source adds, in the proof, that adding this rule to bC gives classical logic.

The source's Theorem 3.19 (p. 54), on disjunctive syllogism, is stated on the page [The three-valued paraconsistent logics Pac, LP and LFI1](three-valued-paraconsistent-logic-pac-and-lp.md).

## Depends on

- [The basic logic of (in)consistency bC](the-basic-logic-of-inconsistency-bc.md)
- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [Paraconsistent logics and logics of formal inconsistency](paraconsistent-logic-and-logics-of-formal-inconsistency.md)
- [The three-valued paraconsistent logics Pac, LP and LFI1](three-valued-paraconsistent-logic-pac-and-lp.md)

## Proof depends on

- [Each formula A ∧ (¬A ∧ ∘A) is a bottom particle of bC](bottom-particle-of-bc.md)
- [Eval](../../../../proof-theory/soundness-of-the-propositional-sequent-calculus/eval.md)
- [Reducing bC consequence to Cmin with one premise per consistency subformula](reducing-bc-consequence-to-cmin.md)
- [Paraconsistent iff not explosive](../paraconsistent-iff-not-explosive.md)
- [Cmin with the explosion schema is sound and complete for classical propositional logic](cmin-with-explosion-axiomatizes-classical-logic.md)

## Expansion

The four results still need separate pages with settled proofs. Missing inputs include the deduction metatheorem (Theorem 3.1, p. 48) and proof by cases (Fact 3.7, p. 49) for bC, soundness for classical truth tables with every $\circ A$ false, counterexamples to (ii)–(xii) in $\mathrm{C_{min}}$, the LFI1 rule classification and the precise scope of the classical-logic claim in Theorem 3.20.

A further lead for Theorem 3.12 is the semantic route the errata point to, in J. Marcos, *Possible-translations semantics for some weak classically-based paraconsistent logics* (research report, 2004; Chapter 2.2 of the thesis), not read for this page. For Theorem 3.18 the source cites a follow-up paper on the semantics of bC and credits the $\mathrm{C_{min}}$ failures to an earlier paper of the authors.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), reproduced as Chapter 1 of J. Marcos's doctoral thesis and paginated 15–108 there, §2, pp. 31–32 (linguistic, deductive and conservative extensions), §3.1, pp. 48–49 (Theorem 3.1 and Fact 3.7), §3.2, pp. 50–51 (Theorem 3.10 and its proof; Theorem 3.12 and its proof), and §3.3, pp. 53–54 (Theorem 3.18, of whose twelve rules (i) holds in bC and (ii)–(xii) fail, with its proof; the remark after it on LFI1, an extension of bC in which every rule holds except (ii) and (vi); Theorem 3.19, disjunctive syllogism; Theorem 3.20, contraposition, with its proof).
- J. Marcos, *Logics of Formal Inconsistency*, doctoral thesis, IFCH, Universidade Estadual de Campinas, and Instituto Superior Técnico, Universidade Técnica de Lisboa, 2005, *Errata to the paper 'A taxonomy of C-systems', and more* (last updated February 2005), pp. 109–118, [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/13.pdf), the entry for page 51, Theorem 3.12, pp. 115–116.
