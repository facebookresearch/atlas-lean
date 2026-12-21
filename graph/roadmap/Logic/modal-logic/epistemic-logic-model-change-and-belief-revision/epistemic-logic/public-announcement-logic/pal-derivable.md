# Theorems of public announcement logic

Fix a nonempty set of propositional letters and a finite nonempty set of agents of size $n$. Use the [PAL grammar](pal-formulas.md) with primitive negation and conjunction and with implication and falsity as abbreviations. The base logic is multi-agent $K_n$ on the announcement-free fragment of this same grammar.

The theorems of public announcement logic over $K_n$ (system $\mathrm{PA}+\mathrm{DIST}!+\mathrm{NEC}!$) form the least set of PAL formulas containing all substitution instances of classical propositional tautologies, the distribution schemes $K_a(G\to H)\to(K_a G\to K_a H)$ for each $a$, the announcement distribution scheme $[F!](G\to H)\to([F!]G\to[F!]H)$, and the four announcement reduction schemes:

- $[F!]p\leftrightarrow(F\to p)$ for each propositional letter $p$;
- $[F!](G\land H)\leftrightarrow([F!]G\land[F!]H)$;
- $[F!]\neg G\leftrightarrow(F\to\neg[F!]G)$;
- $[F!]K_a G\leftrightarrow(F\to K_a(F\to[F!]G))$ for each $a$.

The set is closed under modus ponens (from $G$ and $G\to H$, infer $H$), knowledge necessitation (from a theorem $G$, infer $K_a G$ for each $a$), and announcement necessitation (from a theorem $G$, infer $[F!]G$ for every formula $F$). Apart from the letter $p$ in the first reduction scheme, the formula variables in the schemes and rules range over the full announcement language. Write $\mathrm{PAL}\vdash G$ for membership in this set.

## Depends on

- [Formulas of public announcement logic](pal-formulas.md)

## Proof depends on

None.

## Sources

- Y. Wang and Q. Cao, "On axiomatizations of public announcement logic", *Synthese* 190(Suppl 1) (2013), 103-134, doi:10.1007/s11229-012-0233-5 (not read; unverified); read in the authors' copy (<https://staff.fnwi.uva.nl/j.vanbenthem/delbook/docs/LORIJowncopy.pdf>, dated 10 October 2012): §1.1, p. 2, fn. 1 (multi-agent generalization), p. 3 (System PA: TAUT, DISTK, !ATOM, !NEG, !CON, !K, MP, and NECK), §1.2, p. 4 (DIST! and NEC!), and §2, Corollary 12, p. 10 (system PA + DIST! + NEC!; the authors' copy also includes a primitive constant $\top$).
- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy* (Winter 2016 Edition), E. N. Zalta (ed.), [§2.1](https://plato.stanford.edu/archives/win2016/entries/dynamic-epistemic/#PAL-theory) (PAL language without primitive $\top$), [Appendix D](https://plato.stanford.edu/archives/win2016/entries/dynamic-epistemic/appendix-D-normal-ML.html) (multi-modal $K$), and [Appendix E, §1](https://plato.stanford.edu/archives/win2016/entries/dynamic-epistemic/appendix-E-PAL.html#Pub-Tautology) (restriction of $p$ to propositional letters in the first reduction scheme).
