# A bottom-up automaton for a grammar obfuscation

Given a finite context-free grammar $G$ with productions $A\to BC$ or $A\to b$ over terminal alphabet $\Gamma$, one can compute a bottom-up finite tree automaton recognizing exactly $\operatorname{kop}(G)$. Its ranked alphabet consists of the nullary terminals and two fresh letters: binary $a$ and nullary $c$. The trees to be recognized are obtained from derivations by replacing each binary node with an arbitrary two-port term over $\{a,c\}$, leaving the terminal leaves in order.

## Depends on

- [Kopczyński obfuscation of a context-free grammar](kopczynski-obfuscation.md)
- [Bottom-up finite tree automata](../bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §3, paragraph immediately before Lemma 3.3, including computability from the grammar.
