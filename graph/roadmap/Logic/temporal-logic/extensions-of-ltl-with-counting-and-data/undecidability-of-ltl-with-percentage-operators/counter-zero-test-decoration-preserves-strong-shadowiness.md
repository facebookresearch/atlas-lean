# Decorating first-counter zero-test models preserves strong shadowiness

**Lemma.** Let $\mathcal{A} = (Q, q_0, \delta)$ be a [deterministic Minsky machine](deterministic-minsky-machine-run.md), let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions, let $\Sigma_{\mathcal{A}} \subseteq \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ consist of pairwise distinct atomic propositions $\mathit{from}_q, \mathit{to}_q$ ($q \in Q$), $f\mathit{Val}_c, s\mathit{Val}_c$ ($c \in \{0, +\}$), and $f\mathit{OP}_{\mathit{op}}, s\mathit{OP}_{\mathit{op}}$ ($\mathit{op} \in \{-1, 0, 1\}$), and fix an injective choice of shadow copies $\widetilde{\Sigma_{\mathcal{A}}} = \{\tilde\sigma : \sigma \in \Sigma_{\mathcal{A}}\} \subseteq \mathrm{AP} \setminus (\Sigma_{\mathcal{A}} \cup \{\mathit{wht}, \mathit{shdw}\})$. Define the complemented first-counter formula

$$
\varphi := \neg\bigl([\mathit{wht} \wedge f\mathit{OP}_{+1}] \vee [\mathit{shdw} \wedge \neg\widetilde{f\mathit{OP}_{-1}}]\bigr),
$$

and let $p_\varphi \in \mathrm{AP} \setminus (\Sigma_{\mathcal{A}} \cup \widetilde{\Sigma_{\mathcal{A}}} \cup \{\mathit{wht}, \mathit{shdw}\})$ be a fresh atomic proposition. Let $w$ be a [strongly shadowy](strongly-shadowy-word.md) and [truly $\Sigma_{\mathcal{A}}$-shadowy](truly-sigma-shadowy-word.md) word over $2^{\mathrm{AP}}$ with no occurrences of $p_\varphi$ such that for every even position $2i < |w|$, the set $w_{2i} \cap \Sigma_{\mathcal{A}}$ equals $\{\mathit{from}_q, f\mathit{Val}_f, s\mathit{Val}_s, f\mathit{OP}_{\bar f}, s\mathit{OP}_{\bar s}, \mathit{to}_{q_N}\}$ for a unique tuple $(q, f, s, \bar f, \bar s, q_N)$ and the decoded sequence $\mathrm{run}(w)$ of length $|w|/2$ satisfies properties (P1), (P2) and (P3) of a run of $\mathcal{A}$ together with the first-counter part of (P4) (for every $0 \le i < |w|/2$, $f^i = 0$ if and only if $\sum_{j=0}^{i-1} \bar f^j = 0$, and $f^i = +$ otherwise). Then the word $w'$ obtained from $w$ by adding $p_\varphi$ to the label of every position $j < |w|$ satisfying $w, j \models \varphi$ is strongly shadowy (in particular, $\#_{p_\varphi}(2i) \le i$ for every even position $2i < |w|$).

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Strongly shadowy words](strongly-shadowy-word.md)
- [Truly Σ-shadowy words](truly-sigma-shadowy-word.md)
- [Deterministic Minsky machines and transition runs](deterministic-minsky-machine-run.md)

## Proof depends on

- [Prefix-count characterization of letter transfer on shadowy words](letter-transfer-characterization-on-shadowy-words.md)

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 6.3 (printed numbering), Lemma 8, p. 95 (Section 4.4, Lemma 4.15 and its proof in arXiv:2007.01233v4; the source states the first-counter case only, writing the hypothesis as $w \models \psi^{\mathrm{MFL}}_{\text{enc-basics}} \wedge \mathsf{dehalf}(\psi_{P3}) \wedge \psi'_{P4}$, which enforces these properties by Corollary 4 and the biconditional that p. 92 states $\psi_{P4}$ uses).
