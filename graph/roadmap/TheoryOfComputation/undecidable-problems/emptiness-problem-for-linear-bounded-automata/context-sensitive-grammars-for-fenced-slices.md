# Context-sensitive grammars for halting on fenced input slices

Let $\Gamma$ be a nonempty finite alphabet and $\Delta$ its fenced alphabet. For $u\in\Gamma^*$ and $i,j\ge 0$, write $x_{i,j}(u)$ for the fenced input consisting of a wall, $i$ left padding cells, the symbols of $u$, $j$ right padding cells and a wall.

Let $F$ be a deterministic single-tape machine over $\Delta$ using at most $n+1$ cells on every input of length $n$. Space counts the head cell and the cells on each side up to the outermost nonblank on that side, at each step of the run.

**Theorem.** From the finite transition table and initial state of $F$ one can effectively construct a finite set $N$ of nonterminals, symbols $S,A,B\in N$, a map $h:\Gamma\to N$ and a finite list $P$ of productions over $\Delta$ and $N$ with the following property. For every word $u$, the grammar $G_u$ with terminals $\Delta$, nonterminals $N$, start symbol $S$ and productions $P$ together with the single rule $A\to h(u)B$ is context-sensitive and satisfies

$$
L(G_u)=\{x_{i,j}(u)\mid i,j\in\mathbb N,\ F\text{ halts on }x_{i,j}(u)\}.
$$

Here $h$ acts letter by letter, so the rule for $u=\varepsilon$ is $A\to B$. In particular, for any computable family of words $e(c)$ indexed by codes $c$, the finite production list of $G_{e(c)}$ is computable from $c$ with the symbols numbered once and for all.

## Depends on

- [Fenced alphabet](fence-symbol.md)
- [Fenced input](fence-input.md)
- [Linear bounded automata with space bound $n+1$](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/linear-bounded-automata/is-lba.md)
- [Halting on an input](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
- [Unrestricted grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Context-sensitive grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/is-context-sensitive.md)
- [Language of a grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md)

## Proof depends on

- [Code of a single-tape configuration](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/to-coded-cfg.md)
- [One step on coded configurations](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/coded-step.md)
- [Commutation of a machine step with configuration coding](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/coded-step-to-coded-cfg.md)

## Expansion

A length-preserving grammar simulation of $F$ on marked copies of inputs of length at least two, with the original input as its only terminal output in the halting case and no terminal output otherwise.

## Sources

- ATLAS, `Cslib.Turing.SingleTapeTM` (`FenceSymbol`, `fenceInput`, `IsLBA`, `HaltsOn`) and `Cslib.Language` (`CSGrammar`, `IsContextSensitive`, `language`), for the machine, input and grammar conventions only. The uniform grammar construction is derived here.
