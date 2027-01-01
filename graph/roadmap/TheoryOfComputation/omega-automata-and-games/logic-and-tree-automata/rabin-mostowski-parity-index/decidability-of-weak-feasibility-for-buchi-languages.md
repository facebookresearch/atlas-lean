# Decidability of weak feasibility for Büchi, co-Büchi, and deterministic tree languages

**Theorem.** Given an [alternating Büchi tree automaton](alternating-and-weak-parity-tree-automata.md) (in particular, a nondeterministic [Büchi tree automaton](../../automata-on-infinite-trees/infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)), an alternating co-Büchi tree automaton, or a deterministic parity tree automaton $\mathcal{A}$ over infinite binary trees with [language](../../automata-on-infinite-trees/infinite-tree-automata-model/buchi-tree-automata/language.md) $L = L(\mathcal{A})$, there is an effective procedure deciding whether $L$ is recognized by some [weak alternating tree automaton](alternating-and-weak-parity-tree-automata.md) (that is, whether $L$ belongs to the class of [weakly definable tree languages](../../automata-on-infinite-trees/weakly-definable-tree-languages.md) over infinite binary trees).

## Depends on

- [Alternating and weak parity tree automata](alternating-and-weak-parity-tree-automata.md)
- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Büchi Tree Automaton](../../automata-on-infinite-trees/infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)
- [Language](../../automata-on-infinite-trees/infinite-tree-automata-model/buchi-tree-automata/language.md)
- [Weakly definable tree languages](../../automata-on-infinite-trees/weakly-definable-tree-languages.md)

## Proof depends on

- [Complementation of parity tree automata](../../automata-on-infinite-trees/complementation-of-parity-tree-automata.md)

## Expansion

This page becomes ready once planned pages are added and linked under `## Proof depends on` for $B$-quasi-weak cost automata and cost-function equivalence $\approx$ on infinite trees (Colcombet, Kuperberg, Löding, and Vanden Boom, CSL 2013, Section 2.2, pp. 219–220, and Section 2.3, pp. 220–221), the reduction of weak definability of a nondeterministic Büchi tree language $L$ to $[[\mathcal{B}]] \approx \chi_{\overline{L}}$ (Section 4.1, Theorem 5, p. 222), decidability of cost-function equivalence for parity and $B$-quasi-weak automata (Section 5.1, Theorem 7 and Corollary 8, pp. 225–226), and conversion of alternating Büchi tree automata to nondeterministic Büchi tree automata (used in Section 5.3, p. 227).

## Remarks

The source's claims beyond the statement above. Colcombet, Kuperberg, Löding, and Vanden Boom prove Theorem 10 by reducing weak definability of a nondeterministic Büchi tree language $L = L(\mathcal{U})$ to cost-function equivalence $[[\mathcal{B}]] \approx \chi_{\overline{L}}$ for a $B$-quasi-weak automaton $\mathcal{B}$ (CSL 2013, Section 4, Theorem 5, p. 222) and deciding that equivalence (Section 5.1, Corollary 8, p. 226). Independently of cost functions, Skrzypczak and Walukiewicz prove a topological dichotomy for every nondeterministic Büchi tree automaton $\mathcal{B}$: either $L(\mathcal{B})$ is Borel and WMSO-definable, or $L(\mathcal{B})$ is $\mathbf{\Sigma}^1_1$-complete and not WMSO-definable, and it is effectively decidable which of the two cases holds (ICALP 2016, Section 1, Theorem 1, p. 99:2).

## Sources

- T. Colcombet, D. Kuperberg, C. Löding, and M. Vanden Boom, "Deciding the weak definability of Büchi definable tree languages", *22nd EACSL Annual Conference on Computer Science Logic (CSL 2013)*, LIPIcs 23, Schloss Dagstuhl, 2013, pp. 215–230, doi:10.4230/LIPIcs.CSL.2013.215: Section 2.2, p. 219 (weak and $B$-quasi-weak automata), Section 4, Theorem 5, p. 222, Section 5.1, Corollary 8, p. 226, and Section 5.3, Theorem 10, p. 227 (main decidability theorem for alternating Büchi, alternating co-Büchi, and deterministic parity input automata).
- M. Skrzypczak and I. Walukiewicz, "Deciding the topological complexity of Büchi languages", *43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016)*, LIPIcs 55, Schloss Dagstuhl, 2016, pp. 99:1–99:13, doi:10.4230/LIPIcs.ICALP.2016.99: Section 1, Theorem 1, p. 99:2 (Borel / WMSO-definable versus $\mathbf{\Sigma}^1_1$-complete dichotomy and effective decidability for nondeterministic Büchi tree automata).
