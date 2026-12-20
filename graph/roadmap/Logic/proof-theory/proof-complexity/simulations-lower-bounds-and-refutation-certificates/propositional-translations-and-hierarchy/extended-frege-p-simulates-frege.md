# Extended Frege p-simulates Frege

Every Frege proof is trivially an Extended Frege proof with zero extension axioms, and Extended Frege is polynomially equivalent to circuit-Frege ($\mathrm{P/poly}$-Frege).

Let $\mathcal{F}$ be a Frege system and let $EF$ be the corresponding Extended Frege system adding the extension rule permitting introduction of fresh extension variables $e \leftrightarrow \varphi$ (where $e$ does not occur in $\varphi$, earlier lines, or the conclusion).

**Theorem (Buss–Nordström; Jeřábek; Müller–Tzameret).**

1. *Immediate p-simulation (Buss–Nordström 2021, Section 7.9, crediting Cook–Reckhow 1979):* $EF$ p-simulates $\mathcal{F}$ via the identity map (every $\mathcal{F}$-proof is an $EF$-proof making no use of the extension rule).
2. *Equivalence with circuit-Frege ($\mathrm{P/poly}$-Frege) (Jeřábek 2004, Section 2, Definition 2.3 and Lemmas 2.4–2.5; Müller–Tzameret 2014, Section 1.1):* Any circuit-Frege system $CF$ (Frege proofs manipulating Boolean circuits) p-simulates any $EF$ system (Lemma 2.4), and conversely any $EF$ system p-simulates proofs of formulas in any $CF$ system (Lemma 2.5); thus Extended Frege is polynomially equivalent to $\mathrm{P/poly}$-Frege.

Buss (1987, Section 2, p. 918) poses as open whether $\mathcal{F}$ polynomially bounds $EF$ in proof size — that is, whether there exists a polynomial $q$ such that every $EF$-proof of size $n$ has an $\mathcal{F}$-proof of the same conclusion of size at most $q(n)$ (a size-bound simulation question, without requiring a polynomial-time translation algorithm).

## Depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [Extended Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/extended-frege-system.md)
- [Extended Frege and substitution Frege are p-equivalent](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/extended-frege-p-equivalent-to-substitution-frege.md)
- [Polynomial-time translation of proofs](../../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/frege-system.md)
- [Extended Frege proof systems](../../extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/extended-frege-system.md)

## Sources

- S. R. Buss and J. Nordström, "Proof complexity and SAT solving", in *Handbook of Satisfiability* (2nd ed.), IOS Press, 2021, pp. 233–350, [doi:10.3233/FAIA200990](https://doi.org/10.3233/FAIA200990), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ProofComplexitySAT/FinalGalleys.pdf) (Section 7.9: Frege and Extended Frege definitions and extension axioms, crediting Cook–Reckhow 1979).
- E. Jeřábek, "Dual weak pigeonhole principle, Boolean complexity, and derandomization", *Annals of Pure and Applied Logic* 129(1–3):1–37, 2004, [doi:10.1016/j.apal.2003.12.003](https://doi.org/10.1016/j.apal.2003.12.003), author's copy [https://users.math.cas.cz/~jerabek/papers/wphp.pdf](https://users.math.cas.cz/~jerabek/papers/wphp.pdf) (Section 2, Definition 2.3 and Lemmas 2.4–2.5: p-equivalence of circuit-Frege $CF$ and Extended Frege $EF$ on formulas).
- S. Müller and I. Tzameret, "Short propositional refutations for dense random 3CNF formulas", *Annals of Pure and Applied Logic* 165(12):1864–1918, 2014, [doi:10.1016/j.apal.2014.08.001](https://doi.org/10.1016/j.apal.2014.08.001), author's copy [https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf](https://pure.royalholloway.ac.uk/ws/files/23615316/3CNF_EF.pdf) (Section 1.1: $\mathrm{P/poly}$-Frege is polynomially equivalent to Extended Frege).
- S. R. Buss, "Polynomial size proofs of the propositional pigeonhole principle", *Journal of Symbolic Logic* 52(4):916–927, 1987, [doi:10.2307/2273826](https://doi.org/10.2307/2273826), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/FregePHP_OCR.pdf) (Section 2, p. 918: open question whether Frege polynomially bounds Extended Frege in proof size).
