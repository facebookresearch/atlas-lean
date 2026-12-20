# Kopczyński obfuscation of a context-free grammar

Let $G$ have finite terminal alphabet $\Gamma$, start nonterminal $S$, and productions $A\to BC$ or $A\to b$ for $b\in\Gamma$. Represent a derivation starting at $S$ as an ordered tree: an application of $A\to BC$ is a binary node labeled $A$ with the two subderivations as children, and an application of $A\to b$ is a single leaf labeled $b$. Thus the terminal letters have rank zero. Choose fresh letters $a$ of rank two and $c$ of rank zero.

The *Kopczyński obfuscation* $\operatorname{kop}(G)$ is the union, over these derivation trees $d$, of the sets $\operatorname{kop}(d)$ defined as follows:

- For a single terminal leaf $b$, $\operatorname{kop}(b)=\{b\}$.
- At a node $A(d_1,d_2)$, take all trees $t(u_1,u_2)$ where $t$ is a two-port term over $\{a,c\}$, $u_1\in\operatorname{kop}(d_1)$, and $u_2\in\operatorname{kop}(d_2)$.

The binary term is chosen independently at each occurrence of a nonterminal. Its non-port leaves are labeled $c$, not by grammar terminals.

## Depends on

- [Context-free grammars and their languages](../../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)
- [Chomsky normal form](../../../context-free-languages/grammars-and-pushdown-automata/chomsky-normal-form/is-chomsky-normal-form.md)
- [Ranked tree terms and their ports](ranked-tree-terms-with-ports.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §3, “Kopczyński obfuscation,” especially the two recursive clauses preceding Lemma 3.3. The paper credits E. Kopczyński for the transformation.
