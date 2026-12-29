# From a finite S5ⁿ model to a concurrent game structure with partial observation

Let $n \ge 1$ and let $\Phi$ be an $n$-modal formula of $\mathrm{S5}^n$. Suppose that $\Phi$ is satisfiable in some finite [universal product $\mathrm{S5}^n$-model](universal-product-s5n-models.md) $\mathfrak{M} = (W_1 \times \cdots \times W_n, V)$. Then there exist a finite [concurrent game structure with partial observation](concurrent-game-structure-with-partial-observation.md) $\mathcal{C} = \langle Q, R, \ell, \mathrm{Agt}, \mathcal{M}, \mathrm{Mov}, \mathrm{Edge}, (\sim_a)_{a \in \mathrm{Agt}} \rangle$, with $\mathrm{Agt} = \{a_1, \dots, a_n\}$, $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q \in Q$ and $a \in \mathrm{Agt}$, and uniform observation, together with a state $q_0 \in Q$, such that:

1. $\mathcal{C}, q_0 \models \langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ in $\mathrm{ATL}^*_{sc}$ and $\mathrm{ATL}_{sc}$;
2. $\mathcal{C}, q_0 \models \langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ in $\mathrm{ATL}^*_{sc,0}$ and $\mathrm{ATL}_{sc,0}$,

where $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ and $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle_0 \widehat{\Phi}_0$ are the [translated formulas](s5n-to-atlsc-translation.md) of $\Phi$ under [partial-observation semantics](atlsc-under-partial-observation.md).

## Remarks

The source's claims beyond the statement above. Laroussinie and Markey prove the full-observation forward direction as the first half of Proposition 16 (Section 5.1, pp. 24–25), building $\mathcal{C}_{\mathfrak{M}}$ with $Q = W_1 \times \cdots \times W_n$, $R = Q \times Q$, $\ell(u) = \{P \in \mathrm{AP} \mid u \in V(P)\}$, $\mathrm{Agt} = \{a_1, \dots, a_n\}$, $\mathcal{M} = \{1, \dots, \max_{1 \le i \le n} |W_i|\}$, $\mathrm{Mov}(u, a_i) = \{1, \dots, |W_i|\}$ and $\mathrm{Edge}(u, \langle m_1, \dots, m_n \rangle) = (w^1_{m_1}, \dots, w^n_{m_n})$, and proving $\mathfrak{M}, w \models_{\mathrm{S5}^n} \Psi \iff \mathcal{C}_{\mathfrak{M}}, w' \models_{F_w} \widehat{\Psi}$ by structural induction on $\Psi$. Troquard and Walther prove the analogous forward direction for memoryless full-observation semantics and their formula $\langle{\cdot}\Sigma_\Phi{\cdot}\rangle (\bot \,\mathbf{U}\, \mathrm{tr}(\Phi))$ as `(i) => (ii)` of Lemma 1 (Section 4.2, pp. 11–12). Laroussinie, Markey and Sangnier observe in the proof of Theorem 16 (Section 5, p. 55) that because every strategy quantifier in $\widehat{\Phi}$ is evaluated at a single state and only the move played at that state matters, adding an equivalence relation $\sim$ over states or restricting to memoryless strategies does not change the semantics of $\widehat{\Phi}$, and in Section 2.1 (p. 44) they assume without loss of generality that $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q \in Q$ and $a \in \mathrm{Agt}$.

## Depends on

- [Translation of S5ⁿ formulas into ATLsc](s5n-to-atlsc-translation.md)
- [Universal product S5ⁿ models and finite satisfiability](universal-product-s5n-models.md)
- [Concurrent game structures with partial observation](concurrent-game-structure-with-partial-observation.md)
- [ATLsc and its memoryless and star variants under partial observation](atlsc-under-partial-observation.md)

## Proof depends on

None.

## Sources

- F. Laroussinie and N. Markey, "Augmenting ATL with strategy contexts", *Information and Computation* 245, 2015, pp. 98–123, <https://doi.org/10.1016/j.ic.2014.12.020> (not read; unverified); read in the [authors' copy](https://nicolas.markey.fr/cnrs/PDF/MyPapers/icomp245()-LM.pdf), 51 pp., whose page numbers are used: Section 5.1, Proposition 16, forward direction, pp. 24–25.
- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 2.1, p. 44, and Section 5, proof of Theorem 16, p. 55.
- N. Troquard and D. Walther, "On satisfiability in ATL with strategy contexts", in *Logics in Artificial Intelligence (JELIA 2012)*, Lecture Notes in Computer Science 7519, Springer, 2012, pp. 398–410, <https://doi.org/10.1007/978-3-642-33353-8_31> (not read; unverified); read in the [authors' copy](https://www.inf.unibz.it/~ntroquard/PAPERS/TrWa12jelia.pdf), 13 pp., whose page numbers are used: Section 4.2, Lemma 1, direction `(i) => (ii)`, pp. 11–12.
