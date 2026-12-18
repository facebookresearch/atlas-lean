# Size-preserving weakening in the cut-free intuitionistic first-order sequent calculus

Let $\Gamma$ and $\Delta$ be finite sets of formulas with $\Gamma \subseteq \Delta$, let $\varphi$ be a formula, and let $n \in \mathbb{N}$ in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md). If $\Gamma \Rightarrow \varphi$ has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md) with $n$ nodes, then $\Delta \Rightarrow \varphi$ has a cut-free proof with at most $n$ nodes.

## Depends on

- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Proof depends on

- [Size-preserving term substitution in the cut-free intuitionistic first-order sequent calculus](term-substitution-in-cut-free-intuitionistic-sequent-calculus.md)

## Sources

- F. Pfenning, "Structural Cut Elimination: I. Intuitionistic and Classical Logic", *Information and Computation* 157(1–2) (2000), 84–141, doi:10.1006/inco.1999.2832, <https://www.cs.cmu.edu/~fp/papers/ic00.pdf> (published article copy with journal pagination): Section 2, Lemma 1(1) (p. 91) and Section 3, Lemma 3(1) (p. 94; printed as Lemma 3.1), stating that single-formula weakening preserves derivation structure (iterated over the finite set $\Delta \setminus \Gamma$). Pfenning's calculus `G3` uses multiset antecedents, repeats the principal formula in the premises of left rules, and includes primitive $\top$ and $\neg$; here antecedents are finite sets and the language has only $\bot, \wedge, \vee, \to, \forall, \exists$.
- B. van den Berg, *Proof Theory*, University of Amsterdam lecture notes, 2018, Chapter 13, <https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Proof_Theory_2018/handout_9.pdf>: Section 2, Lemma 2.1 (p. 3, size-preserving and cut-rank-preserving weakening for $\Gamma \subseteq \Gamma'$, specialized to cut rank $0$). Van den Berg's calculus uses atomic initial sequents and the two-formula left conjunction rule; here initial sequents hold for arbitrary formulas and left conjunction uses the two projection rules.
