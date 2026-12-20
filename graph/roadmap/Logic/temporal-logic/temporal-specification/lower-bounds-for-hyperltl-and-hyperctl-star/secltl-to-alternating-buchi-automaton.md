# Alternating Büchi automaton for a SecLTL formula

**Proposition (Dimitrova, Finkbeiner, Kovács, Rabe and Seidl).** For every input-enabled transition system $M = (\mathcal{V}_{\mathcal{I}}, \mathcal{V}_{\mathcal{O}}, S, s_0, \delta)$ and every [SecLTL](secltl.md) formula $\varphi$, there is an [alternating Büchi word automaton](../../../../TheoryOfComputation/omega-automata-and-games/alternating-automata/alternating-buchi-automata.md) $\mathcal{A}_{M, \varphi} = (Q, q_0, \Sigma, \rho, F)$ with state set $Q$, initial state $q_0 \in Q$, alphabet $\Sigma = \mathrm{vals}(\mathcal{V}_{\mathcal{I}} \cup \mathcal{V}_{\mathcal{O}})$, transition function $\rho : Q \times \Sigma \to \mathcal{B}^+(Q)$ into positive Boolean formulas over $Q$, and accepting set $F \subseteq Q$ such that $|Q| \in O(|\varphi| \cdot |S|^2)$ and, for every path $\pi \in \mathrm{Paths}_{s_0, M}$, $\pi \in L_\omega(\mathcal{A}_{M, \varphi})$ if and only if $M, s_0, \pi \models \varphi$.

## Depends on

- [SecLTL](secltl.md)
- [Alternating Büchi automata](../../../../TheoryOfComputation/omega-automata-and-games/alternating-automata/alternating-buchi-automata.md)

## Proof depends on

None.

## Sources

- R. Dimitrova, B. Finkbeiner, M. Kovács, M. N. Rabe and H. Seidl, "Model Checking Information Flow in Reactive Systems", in *Verification, Model Checking, and Abstract Interpretation (VMCAI 2012)*, Lecture Notes in Computer Science 7148, Springer, 2012, pp. 169–185, doi:[10.1007/978-3-642-27940-9_12](https://doi.org/10.1007/978-3-642-27940-9_12); read in the accepted post-peer-review copy at White Rose Research Online, <https://eprints.whiterose.ac.uk/156479/7/vmcai12.pdf> (whose page numbers are used): Section 2, Definitions 2 and 5 (pp. 3–4), and Section 3.2, Definition 9 and Proposition 1 (pp. 8–10).
