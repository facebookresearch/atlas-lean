# Log-space translation from Minsky counter automata to two-register future freeze LTL and one-way two-register universal automata

**Lemma (Demri and Lazić, proof of Theorem 5.4).** Given a [Minsky counter automaton](minsky-counter-automata.md) $\mathcal C = \langle \Sigma, Q, q_I, n, \delta, F \rangle$, let $L = \{\mathtt{inc}, \mathtt{dec}, \mathtt{ifz}\} \times \{1, \dots, n\}$, let $\widehat{\Sigma} = Q \times (\Sigma \uplus \{\varepsilon\}) \times L \times Q$, and let $\widetilde{\Sigma} = \widehat{\Sigma} \uplus (\{\mathtt{hi}, \mathtt{lo}\} \times \{1, \dots, n\})$. For any [data word](data-words.md) $\sigma$ over $\widetilde{\Sigma}$, let $\sigma \upharpoonright \widehat{\Sigma}$ be the subsequence of letters in $\widehat{\Sigma}$, and write $\overline{\sigma} = \overline{\sigma \upharpoonright \widehat{\Sigma}}$ for the word over $\Sigma$ obtained by taking the second component of each $\widehat{\Sigma}$-letter and deleting every $\varepsilon$. One can construct, via functions [computable in logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md) from $\mathcal C$ (under the standard bitstring codings):

- sentences $\psi^{<\omega}_{\mathcal C}$ and $\psi^\omega_{\mathcal C}$ of [$\mathrm{LTL}^{\downarrow}_2(\mathsf X, \mathsf F)$](freeze-ltl-over-data-words.md) over $\widetilde{\Sigma}$, and
- [register automata](two-way-alternating-register-automata.md) $\mathcal B^{<\omega}_{\mathcal C}, \mathcal B^\omega_{\mathcal C} \in 1\mathrm{URA}_2$ over $\widetilde{\Sigma}$,

such that for both $\alpha \in \{<\omega, \omega\}$,

$$
\mathrm{L}^\alpha(\mathcal C) = \{\overline{\sigma} : \sigma \in \mathrm{L}^\alpha(\psi^\alpha_{\mathcal C})\} = \{\overline{\sigma} : \sigma \in \mathrm{L}^\alpha(\mathcal B^\alpha_{\mathcal C})\}.
$$

In particular, $\mathrm{L}^{<\omega}(\mathcal C) \neq \emptyset$ iff $\mathrm{L}^{<\omega}(\psi^{<\omega}_{\mathcal C}) \neq \emptyset$ iff $\mathrm{L}^{<\omega}(\mathcal B^{<\omega}_{\mathcal C}) \neq \emptyset$, and $\mathrm{L}^\omega(\mathcal C) \neq \emptyset$ iff $\mathrm{L}^\omega(\psi^\omega_{\mathcal C}) \neq \emptyset$ iff $\mathrm{L}^\omega(\mathcal B^\omega_{\mathcal C}) \neq \emptyset$.

## Depends on

- [Data words](data-words.md)
- [Minsky counter automata](minsky-counter-automata.md)
- [Linear temporal logic with the freeze quantifier over data words](freeze-ltl-over-data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [Log-space computable functions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)

## Proof depends on

- [Boolean closure properties of register automata](closure-properties-of-register-automata.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 5, proof of Theorem 5.4 (pp. 25–27).
- A. Lisitsa and I. Potapov, "Temporal logic with predicate $\lambda$-abstraction", in *12th International Symposium on Temporal Representation and Reasoning (TIME 2005)*, IEEE Computer Society, pp. 147–155, Section 4 (not read; unverified), cited by Demri and Lazić (p. 26) for the related pebble modelling of Minsky machines.
