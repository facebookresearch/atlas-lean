# Equivalence of finite S5ⁿ satisfiability and partial-observation ATLsc satisfiability

Let $n \ge 1$ and let $\Phi$ be an $n$-modal formula of $\mathrm{S5}^n$, with [translated formulas](s5n-to-atlsc-translation.md) $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ and $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$. Then the following five conditions are equivalent:

1. $\Phi$ is satisfiable in some finite [universal product $\mathrm{S5}^n$-model](universal-product-s5n-models.md);
2. $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ is satisfiable in some finite [CGSO](concurrent-game-structure-with-partial-observation.md) (with $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q, a$ and $\{a_1, \dots, a_n\} \subseteq \mathrm{Agt}$) under [$\mathrm{ATL}^*_{sc}$](atlsc-under-partial-observation.md);
3. $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ is satisfiable in some such finite CGSO under $\mathrm{ATL}_{sc}$;
4. $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ is satisfiable in some such finite CGSO under $\mathrm{ATL}^*_{sc,0}$;
5. $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ is satisfiable in some such finite CGSO under $\mathrm{ATL}_{sc,0}$.

Moreover, under fixed computable Gödel numberings of $\mathrm{S5}^n$ formulas and of state formulas of each of the four logics, the maps $\Phi \mapsto \langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ and $\Phi \mapsto \langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ are computable.

## Remarks

The source's claims beyond the statement above. Laroussinie and Markey state the full-observation equivalence over both finite and infinite structures as Proposition 16 (Section 5.1, pp. 24–26), crediting Troquard and Walther's Lemma 1 (Section 4.2, pp. 11–12), and Laroussinie, Markey and Sangnier extend the finite case to partial observation and memoryless strategies in the proof of Theorem 16 (Section 5, pp. 55–56). Since $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ lies in $\mathrm{ATL}_{sc} \subseteq \mathrm{ATL}^*_{sc}$ and $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ lies in $\mathrm{ATL}_{sc,0} \subseteq \mathrm{ATL}^*_{sc,0}$, the same translations witness many-one reductions from finite $\mathrm{S5}^n$ satisfiability to CGSO satisfiability for all four logics.

## Depends on

- [Translation of S5ⁿ formulas into ATLsc](s5n-to-atlsc-translation.md)
- [Universal product S5ⁿ models and finite satisfiability](universal-product-s5n-models.md)
- [Concurrent game structures with partial observation](concurrent-game-structure-with-partial-observation.md)
- [ATLsc and its memoryless and star variants under partial observation](atlsc-under-partial-observation.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From a finite S5ⁿ model to a concurrent game structure with partial observation](s5n-model-to-cgso-satisfaction.md)
- [From a concurrent game structure with partial observation to a finite S5ⁿ model](cgso-satisfaction-to-s5n-model.md)

## Sources

- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 5, proof of Theorem 16, pp. 55–56.
- F. Laroussinie and N. Markey, "Augmenting ATL with strategy contexts", *Information and Computation* 245, 2015, pp. 98–123, <https://doi.org/10.1016/j.ic.2014.12.020> (not read; unverified); read in the [authors' copy](https://nicolas.markey.fr/cnrs/PDF/MyPapers/icomp245()-LM.pdf), 51 pp., whose page numbers are used: Section 5.1, Proposition 16, pp. 24–26.
- N. Troquard and D. Walther, "On satisfiability in ATL with strategy contexts", in *Logics in Artificial Intelligence (JELIA 2012)*, Lecture Notes in Computer Science 7519, Springer, 2012, pp. 398–410, <https://doi.org/10.1007/978-3-642-33353-8_31> (not read; unverified); read in the [authors' copy](https://www.inf.unibz.it/~ntroquard/PAPERS/TrWa12jelia.pdf), 13 pp., whose page numbers are used: Section 4.2, Lemma 1, pp. 11–12.
