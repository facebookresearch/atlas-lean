# From a concurrent game structure with partial observation to a finite S5ⁿ model

Let $n \ge 1$ and let $\Phi$ be an $n$-modal formula of $\mathrm{S5}^n$. Suppose there exist a finite [concurrent game structure with partial observation](concurrent-game-structure-with-partial-observation.md) $\mathcal{C} = \langle Q, R, \ell, \mathrm{Agt}, \mathcal{M}, \mathrm{Mov}, \mathrm{Edge}, (\sim_a)_{a \in \mathrm{Agt}} \rangle$ with $\{a_1, \dots, a_n\} \subseteq \mathrm{Agt}$ and $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q \in Q$ and $a \in \mathrm{Agt}$, and a state $q \in Q$, such that any one of the following holds under [partial-observation semantics](atlsc-under-partial-observation.md):

1. $\mathcal{C}, q \models \langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ in $\mathrm{ATL}^*_{sc}$ or $\mathrm{ATL}_{sc}$;
2. $\mathcal{C}, q \models \langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ in $\mathrm{ATL}^*_{sc,0}$ or $\mathrm{ATL}_{sc,0}$,

where $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ and $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ are the [translated formulas](s5n-to-atlsc-translation.md) of $\Phi$. Then $\Phi$ is satisfiable in some finite [universal product $\mathrm{S5}^n$-model](universal-product-s5n-models.md).

## Remarks

The source's claims beyond the statement above. Laroussinie, Markey and Sangnier prove this direction in the proof of Theorem 16 (Section 5, pp. 55–56): given a CGSO $\mathcal{C}$ with agent set $\{a_1, \dots, a_k\}$ (printed as $k \le n$ on p. 55, a typographical slip for $k \ge n$, since the next sentence treats $k > n$) and a strategy $F$ for $\mathrm{Agt}$ witnessing $\mathcal{C}, q \models_F \widehat{\Phi}$, any extra agents $a_{n+1}, \dots, a_k$ are fixed to their first moves selected by $F$ from $q$, leaving an $n$-agent structure on $\{a_1, \dots, a_n\}$, from which the finite $\mathrm{S5}^n$-model construction of Laroussinie and Markey (Section 5.1, Proposition 16, pp. 25–26, with footnote 2 on p. 26 noting that finiteness includes the move set) yields a finite universal product $\mathrm{S5}^n$-model on $W_1 \times \cdots \times W_n$ with $W_i = \mathrm{Mov}(q, a_i)$ and $V(\mathbf{m}) = \{P \in \mathrm{AP} \mid P \in \ell(\mathrm{Edge}'(q, \mathbf{m}))\}$. Laroussinie, Markey and Sangnier observe that because every strategy quantifier in $\widehat{\Phi}$ is evaluated at the single initial state $q$ and only the moves chosen at $q$ matter, adding an observation relation or restricting to memoryless strategies does not change the semantics (Section 5, pp. 55–56), under the standing assumption $\mathrm{Mov}(q', a) = \mathcal{M}$ of Section 2.1 (p. 44). Troquard and Walther give the corresponding converse for memoryless full-observation semantics and $\langle{\cdot}\Sigma_\Phi{\cdot}\rangle (\bot \,\mathbf{U}\, \mathrm{tr}(\Phi))$ as `(ii) => (i)` of Lemma 1 (Section 4.2, p. 12).

## Depends on

- [Translation of S5ⁿ formulas into ATLsc](s5n-to-atlsc-translation.md)
- [Universal product S5ⁿ models and finite satisfiability](universal-product-s5n-models.md)
- [Concurrent game structures with partial observation](concurrent-game-structure-with-partial-observation.md)
- [ATLsc and its memoryless and star variants under partial observation](atlsc-under-partial-observation.md)

## Proof depends on

None.

## Sources

- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 2.1, p. 44, and Section 5, proof of Theorem 16, pp. 55–56.
- F. Laroussinie and N. Markey, "Augmenting ATL with strategy contexts", *Information and Computation* 245, 2015, pp. 98–123, <https://doi.org/10.1016/j.ic.2014.12.020> (not read; unverified); read in the [authors' copy](https://nicolas.markey.fr/cnrs/PDF/MyPapers/icomp245()-LM.pdf), 51 pp., whose page numbers are used: Section 5.1, Proposition 16, converse direction and footnote 2, pp. 25–26.
- N. Troquard and D. Walther, "On satisfiability in ATL with strategy contexts", in *Logics in Artificial Intelligence (JELIA 2012)*, Lecture Notes in Computer Science 7519, Springer, 2012, pp. 398–410, <https://doi.org/10.1007/978-3-642-33353-8_31> (not read; unverified); read in the [authors' copy](https://www.inf.unibz.it/~ntroquard/PAPERS/TrWa12jelia.pdf), 13 pp., whose page numbers are used: Section 4.2, Lemma 1, direction `(ii) => (i)`, p. 12.
