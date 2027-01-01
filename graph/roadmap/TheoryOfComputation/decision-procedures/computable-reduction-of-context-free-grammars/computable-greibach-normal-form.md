# Greibach normal form of an encoded grammar is computable

Let $T$ be a type of terminals with decidable equality and a primitive recursive encoding.

**Theorem.** There is a computable function that sends each [encoded context-free grammar](../encodings-of-context-free-grammars/encoded-cfg.md)
$g$ over $T$ to an encoded context-free grammar $g'$ over $T$ such that

- every production of $g'$ has the form $A \to a B_1 \cdots B_m$ with a terminal $a$, nonterminals $B_1, \dots, B_m$ and $m \ge 0$;
- the language of $g'$ consists of the nonempty words of the language of $g$.

In particular $g'$ is in [Greibach normal form](../../automata-and-formal-languages/context-free-grammars-and-parsing/greibach-normal-form/is-greibach-normal-form.md)
and has no empty production. The existence of an equivalent grammar in this form, without the algorithm and also for languages that contain
the empty word, is
[Greibach normal form: every context-free grammar has an equivalent one](../../automata-and-formal-languages/context-free-grammars-and-parsing/greibach-normal-form/exists-greibach-normal-form.md).

## Depends on

- [Encoded context-free grammars](../encodings-of-context-free-grammars/encoded-cfg.md)
- [Greibach normal form](../../automata-and-formal-languages/context-free-grammars-and-parsing/greibach-normal-form/is-greibach-normal-form.md)

## Proof depends on

- [Reduction of an encoded grammar](reduce.md),
  [The reduced grammar generates the language minus the empty word](language-reduce.md),
  [The reduced grammar has no empty and no unit productions](is-reduced-reduce.md) and
  [Reduction is primitive recursive](primrec-reduce.md), for a grammar without empty and unit productions, on which the elimination of left
  recursion starts
- [Moving terminals after the first place of a right-hand side to new nonterminals](terminals-after-the-first-place-become-nonterminals.md), for the first step from the reduced grammar
- [Substituting a nonterminal in a production keeps the language](substituting-a-nonterminal-in-a-production.md), for the last step

## Expansion

A good expansion checks the statement against a source on the Greibach normal form, with an exact theorem and page, and gives pages to:

- the encoded grammar in which every production begins with a terminal or continues with nonterminals only, computed from the
  [reduced grammar](reduce.md), which has [a page](terminals-after-the-first-place-become-nonterminals.md);
- the encoded grammar with a further nonterminal $[A, B]$ for each pair of nonterminals, which generates the words that follow $B$ in the
  leftmost derivations from $A$ that keep a nonterminal in the first place, and its language;
- the substitution of the first nonterminal in the productions that still begin with one, whose language step has [a page](substituting-a-nonterminal-in-a-production.md); what is left is its use on the grammar with the nonterminals $[A,B]$.

## Sources

The main result is derived here. The following source is credited for the normal form only.

- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, §4.6, Theorem 4.6
  (not read; unverified).
