# Log-space translation from Minsky counter automata to one-register past freeze LTL and two-way one-register automata

**Lemma (Demri and Lazić, proof of Theorem 5.4).** Given a [Minsky counter automaton](minsky-counter-automata.md) $\mathcal C = \langle \Sigma, Q, q_I, n, \delta, F \rangle$, let $L = \{\mathtt{inc}, \mathtt{dec}, \mathtt{ifz}\} \times \{1, \dots, n\}$ and $\widehat{\Sigma} = Q \times (\Sigma \uplus \{\varepsilon\}) \times L \times Q$, and for any [data word](data-words.md) $\sigma$ over $\widehat{\Sigma}$ with $\mathrm{str}(\sigma) = \langle q_0, w_0, l_0, q'_0 \rangle \langle q_1, w_1, l_1, q'_1 \rangle \cdots$, write $\overline{\sigma} = w_0 w_1 \cdots$ (dropping $\varepsilon$). One can construct, via functions [computable in logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md) from $\mathcal C$ (under the standard bitstring codings):

- sentences $\phi^{<\omega}_{\mathcal C}$ and $\phi^\omega_{\mathcal C}$ of [$\mathrm{LTL}^{\downarrow}_1(\mathsf X, \mathsf F, \mathsf F^{-1})$](freeze-ltl-over-data-words.md) over $\widehat{\Sigma}$,
- a [register automaton](two-way-alternating-register-automata.md) $\mathcal A^{<\omega}_{\mathcal C} \in 2\mathrm{DRA}_1$ over $\widehat{\Sigma}$, and
- a register automaton $\mathcal A^\omega_{\mathcal C} \in 2\mathrm{URA}_1$ over $\widehat{\Sigma}$,

such that for both $\alpha \in \{<\omega, \omega\}$,

$$
\mathrm{L}^\alpha(\mathcal C) = \{\overline{\sigma} : \sigma \in \mathrm{L}^\alpha(\phi^\alpha_{\mathcal C})\} = \{\overline{\sigma} : \sigma \in \mathrm{L}^\alpha(\mathcal A^\alpha_{\mathcal C})\}.
$$

In particular, $\mathrm{L}^{<\omega}(\mathcal C) \neq \emptyset$ iff $\mathrm{L}^{<\omega}(\phi^{<\omega}_{\mathcal C}) \neq \emptyset$ iff $\mathrm{L}^{<\omega}(\mathcal A^{<\omega}_{\mathcal C}) \neq \emptyset$, and $\mathrm{L}^\omega(\mathcal C) \neq \emptyset$ iff $\mathrm{L}^\omega(\phi^\omega_{\mathcal C}) \neq \emptyset$ iff $\mathrm{L}^\omega(\mathcal A^\omega_{\mathcal C}) \neq \emptyset$.

## Depends on

- [Data words](data-words.md)
- [Minsky counter automata](minsky-counter-automata.md)
- [Linear temporal logic with the freeze quantifier over data words](freeze-ltl-over-data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [Log-space computable functions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)

## Proof depends on

- [Increment-decrement data-word encoding of Minsky counter automaton runs](increment-decrement-encoding-of-minsky-runs.md)
- [Boolean closure properties of register automata](closure-properties-of-register-automata.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 5, proof of Theorem 5.2 (pp. 23–24, Figure 11) and proof of Theorem 5.4 (pp. 25–26).
