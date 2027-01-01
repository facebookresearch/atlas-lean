# Encoding Turing machine halting by sentences over continuous monotone real functions with finitely many flat intervals

Blank-tape halting of a Turing machine is captured by satisfiability of an $\mathrm{FS}$ sentence in some continuous monotone real function having finitely many intervals of constancy.

**Lemma (Friedman and Seress).** Let $F$ be the family of all [continuous](../../../../../Topology/topological-spaces/continuous-map.md) monotone functions from $\mathbb{R}$ to $\mathbb{R}$ that are constant on an arbitrary finite number of intervals. Given a Turing machine $T$ with tape symbols $\{a_0, \dots, a_h\}$ (where $a_0$ is the blank symbol) and states $\{q_0, q_1, \dots, q_k\}$ (where $q_0$ is the initial state and $q_1$ is the final state), one can effectively construct (via a computable map $T \mapsto \varphi(T)$) an [FS sentence](fs-language-and-separated-sentences.md) $\varphi(T)$ such that $(\exists f \in F)\,\varphi(T)$ is true if and only if $T$, started with an empty tape, halts after finitely many steps (Cantone, Omodeo and Spartà, 2012, Section 1.3, p. 328).

## Depends on

- [First-order sentences about one real function and separated formulas](fs-language-and-separated-sentences.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

None.

## Expansion

Cantone, Omodeo and Spartà (2012, Section 1.3, p. 328) state the existence of $\varphi(T)$ without giving the construction or proof, attributing the result to Friedman and Seress (1990, Section 1) (not read; unverified). A good expansion reads Friedman and Seress (1990, Section 1), specifies the exact Turing-machine convention and the effective construction $T \mapsto \varphi(T)$, and proves that $(\exists f \in F)\,\varphi(T)$ holds if and only if $T$ halts from the empty tape.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1.3, p. 328.
- H. Friedman and Á. Seress, "Decidability in elementary analysis. II", *Advances in Mathematics* 79(1), pp. 1–17, 1990, doi:[10.1016/0001-8708(90)90056-S](https://doi.org/10.1016/0001-8708(90)90056-S): cited by Cantone, Omodeo and Spartà (2012, p. 329) as Section 1 (not read; unverified).
