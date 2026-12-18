# Size-preserving term substitution in the cut-free intuitionistic first-order sequent calculus

Let $\Gamma$ be a finite set of formulas, $\varphi$ a formula, $x$ a variable, $t$ a term, and $n \in \mathbb{N}$ in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md). Write $\Gamma[x := t] = \{\psi[x := t] \mid \psi \in \Gamma\}$. If $\Gamma \Rightarrow \varphi$ has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md) with $n$ nodes, then $\Gamma[x := t] \Rightarrow \varphi[x := t]$ has a cut-free proof with at most $n$ nodes.

## Depends on

- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Proof depends on

None.

## Sources

- F. Pfenning, "Structural Cut Elimination: I. Intuitionistic and Classical Logic", *Information and Computation* 157(1–2) (2000), 84–141, doi:10.1006/inco.1999.2832, <https://www.cs.cmu.edu/~fp/papers/ic00.pdf> (published article copy with journal pagination): Section 2, Lemma 1(3) (p. 91) and Section 3, Lemma 3(3) (pp. 94–95; printed as Lemma 3.1 on p. 94), stating that term substitution preserves derivation structure. Pfenning's calculus `G3` uses multiset antecedents, repeats the principal formula in the premises of left rules, and includes primitive $\top$ and $\neg$; here antecedents are finite sets with contraction built into set union $\Gamma, \varphi = \Gamma \cup \{\varphi\}$, and the language has only $\bot, \wedge, \vee, \to, \forall, \exists$, as on the linked sequent calculus page.
- B. van den Berg, *Proof Theory*, University of Amsterdam lecture notes, 2018, Chapter 13, <https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Proof_Theory_2018/handout_9.pdf>: Section 2, Lemma 2.3 (p. 4, size-preserving and cut-rank-preserving substitution, specialized to cut rank $0$). Van den Berg's calculus uses atomic initial sequents and the two-formula left conjunction rule; here initial sequents hold for arbitrary formulas and left conjunction uses the two projection rules.
