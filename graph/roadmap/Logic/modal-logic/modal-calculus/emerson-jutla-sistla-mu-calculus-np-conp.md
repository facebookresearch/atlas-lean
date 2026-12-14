# Emerson–Jutla–Sistla: μ-calculus model checking in NP ∩ coNP

Deciding whether a finite Kripke structure satisfies a modal mu-calculus formula is equivalent in polynomial time to solving parity games, and this model-checking problem lies in NP intersected with coNP.

**Theorem (Emerson, Jutla and Sistla, 2001).** The model-checking problem for the modal $\mu$-calculus, given a finite Kripke structure $\mathcal K$, a state $s$ and a closed formula $\varphi$, decide whether $(\mathcal K, s) \models \varphi$, is polynomial-time equivalent to the problem of deciding the winner of a finite parity game from a given vertex. Consequently it belongs to $\mathrm{NP} \cap \mathrm{coNP}$. Moreover, for formulas of alternation depth $d$ the problem is solvable in time $O\bigl((|\mathcal K| \cdot |\varphi|)^{d+1}\bigr)$, and for the alternation-free fragment in time linear in $|\mathcal K| \cdot |\varphi|$.

## Expansion

The reduction builds the model-checking game on positions (state, subformula), whose priorities record the alternation of least and greatest fixed points, so Verifier wins exactly at the satisfied positions; conversely, for each priority index, the winning region of the parity games of this index is defined by one fixed $\mu$-calculus formula of the same index. Membership in $\mathrm{NP} \cap \mathrm{coNP}$ follows from positional determinacy, since a positional winning strategy can be guessed and verified in polynomial time.

Key unstated prerequisites needed before this node is ready for formalization:

- Model-checking games for the modal $\mu$-calculus with priorities given by fixed-point alternation
- Positional determinacy of finite parity games

## Depends on

- [Formulas of the modal μ-calculus](mu-formula.md)

## Proof depends on

- [Parity games on arbitrary arenas are positionally determined](../../../TheoryOfComputation/omega-automata-and-games/muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)

## Sources

- E. A. Emerson, C. S. Jutla and A. P. Sistla, "On model checking for the μ-calculus and its fragments", Theoretical Computer Science 258(1–2) (2001), 491–522, [doi:10.1016/S0304-3975(00)00034-7](https://doi.org/10.1016/S0304-3975%2800%2900034-7) (main theorems, Sections 3–4).
