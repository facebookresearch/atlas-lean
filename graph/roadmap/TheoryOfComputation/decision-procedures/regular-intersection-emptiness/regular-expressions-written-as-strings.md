# Regular expressions written as strings

A regular expression over an alphabet $\Sigma$ can be written as a word over $\Sigma \cup \{\emptyset, \epsilon, (, ), |, *\}$, with concatenation written by juxtaposition, alternation by $|$ and Kleene star by $*$.

Let $\Sigma$ be an alphabet, and let $\emptyset$, $\epsilon$, $($, $)$, $|$ and $*$ be six distinct symbols not in $\Sigma$; the symbol $\epsilon$ is a letter of the extended alphabet, not the empty word $\varepsilon$. The *regular expressions over $\Sigma$ written as strings* are the words over $\Sigma \cup \{\emptyset, \epsilon, (, ), |, *\}$ derived from $E$ in the grammar

$$
E ::= T \mid E\,|\,T, \qquad T ::= F \mid T\,F, \qquad F ::= \emptyset \mid \epsilon \mid a \mid (E) \mid F*,
$$

where $a$ ranges over $\Sigma$. The grammar is unambiguous: each such word has exactly one derivation, and the language $L(E) \subseteq \Sigma^*$ that it denotes is defined along it:

$$
L(\emptyset) = \emptyset, \quad L(\epsilon) = \{\varepsilon\}, \quad L(a) = \{a\}, \quad L((E)) = L(E), \quad L(F*) = L(F)^*, \quad L(T\,F) = L(T)\,L(F), \quad L(E\,|\,T) = L(E) \cup L(T).
$$

So $*$ binds tighter than concatenation, and concatenation binds tighter than $|$. Every such word is nonempty.

## Depends on

None.

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Section 5, the paragraph before Definition 6 (regular expressions over $\Sigma$ written over the symbols $\emptyset, \epsilon, (, ), |, *$, with concatenation implicit and alternation written $|$) and the proof of Theorem 4 (the symbol $\epsilon$ as the expression denoting $\{\varepsilon\}$). The source gives no grammar; the one above, with the usual precedence of star over concatenation over alternation, is the reading used here.
- J. E. Hopcroft, R. Motwani and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, 3rd edition, Pearson, 2007, Section 3.1.3 (the precedence of the regular-expression operators: star, then concatenation, then union).
