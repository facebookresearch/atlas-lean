# Binary non-erasing pattern inclusion with bounded variable alphabets

Let the terminal alphabet have two letters. Given patterns $U$ and $V$, over variable alphabets of sizes $3$ and $2554$ respectively, it is undecidable whether $L_{NE}(U)\subseteq L_{NE}(V)$. The patterns may contain terminals. Their languages use terminal-preserving substitutions with nonempty images for the variables, without any regular or length constraints.

## Depends on

- [Pattern](pattern.md)
- [Non-erasing pattern language](non-erasing-language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Neary–Woods small universal Turing machines](../../../turing-machines/universal-machines/small-universal-turing-and-register-machines/neary-woods-small-universal-turing-machines.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Joachim Bremer and Dominik D. Freydenberger, [“Inclusion Problems for Patterns with a Bounded Number of Variables”](https://doi.org/10.1016/j.ic.2012.10.003), *Information and Computation* 220–221 (2012), Theorem 3.10, as stated in Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §2, pp. 140:4–140:5, Theorem 3.
- Dirk Nowotka and Max Wiedenhöft, [CPM 2025](https://doi.org/10.4230/LIPIcs.CPM.2025.4), proof of Theorem 12 and Appendix B, on the universal machine used in Bremer and Freydenberger's construction.
