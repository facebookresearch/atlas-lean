# Language accepted at a state of a pomset automaton

Let $A$ be a [pomset automaton](pomset-automaton-data.md) over an alphabet $\Sigma$,
with state set $Q$ and accepting set $F\subseteq Q$. Fix $q\in Q$. Its language at $q$
is the set of [pomsets](pomsets.md) on which a [trace](pomset-automaton-traces.md)
from $q$ ends in an accepting state:

$$
L_A(q)=\{U: \exists r\in F,\ q\xrightarrow{U}_A r\}.
$$

The definition takes the starting state as an argument; the automaton itself has no
designated start. There is no finiteness assumption on the alphabet or state set,
and no additional constraint on the automaton's transitions. The set consists only of
series-parallel pomsets because [every trace has that property](series-parallel.md).

## Related topics

- [Series-parallel rational languages](series-parallel-rational-languages.md)
- [Languages of context-free pomset grammars](context-free-pomset-grammar-languages.md)
- Wanted correspondence over a finite alphabet: [finite automaton to grammar](exists-grammar-of-finite-pa.md) and [grammar to finite automaton](exists-finite-pa-of-grammar.md).
- Wanted Kleene correspondence over a finite alphabet: [well-nested, finitely supported automaton to expression](exists-expression-of-well-nested.md) and [expression to well-nested, finitely supported automaton](exists-well-nested-of-expression.md).

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, [On series-parallel pomset languages: rationality, context-freeness and automata](https://arxiv.org/abs/1812.03058v2), *J. Log. Algebr. Methods Program.* 103 (2019), 130–153, version 2, Definition 3.2.
