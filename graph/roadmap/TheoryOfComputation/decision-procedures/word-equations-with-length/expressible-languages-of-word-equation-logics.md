# Languages expressible by word equations with length and regular constraints

A quantifier-free formula built from word equations, possibly with regular and length constraints, together with one of its variables, defines a language: the set of values that variable takes in the assignments satisfying the formula.

Let $\Sigma$ be a finite alphabet of letters, fixed in advance, and let $X$ be an infinite set of variables disjoint from $\Sigma$. A *word equation* is a pair $(\alpha, \beta)$ of words over $X \cup \Sigma$, written $\alpha \doteq \beta$. An *assignment* $h$ maps each variable to a word over $\Sigma$, possibly the empty word; it extends to words over $X \cup \Sigma$ as the morphism of free monoids that fixes every letter, and it satisfies $\alpha \doteq \beta$ when $h(\alpha) = h(\beta)$. Each of the following four logics closes its atoms under $\wedge$, $\vee$ and $\neg$, has no quantifiers, and evaluates the connectives in the usual way.

- **WE**: the atoms are word equations.
- **WE + REG**: the atoms are word equations and *regular constraints* $x \in L$, for a variable $x$ and a regular language $L \subseteq \Sigma^*$, that is, one denoted by a regular expression over $\Sigma$; an assignment $h$ satisfies $x \in L$ when $h(x) \in L$.
- **WE + LEN**: the atoms are word equations and *length constraints* $c_0 + \sum_{i=1}^{k} c_i |x_i| = 0$, for integers $c_0, c_1, \dots, c_k$ and variables $x_1, \dots, x_k$; an assignment $h$ satisfies it when $c_0 + \sum_{i=1}^{k} c_i |h(x_i)| = 0$, where $|w|$ is the length of the word $w$.
- **WE + LEN + REG**: the atoms are word equations, regular constraints and length constraints.

For a formula $\psi$ of one of these logics $T$ and a variable $x$ occurring in $\psi$, the *language expressed by $x$ in $\psi$* is

$$\{h(x) : h \text{ an assignment satisfying } \psi\} \subseteq \Sigma^*.$$

A language $L \subseteq \Sigma^*$ is *expressible in $T$* when it is the language expressed by some variable in some formula of $T$, and $\mathcal L_\Sigma(T)$ denotes the class of languages over $\Sigma$ expressible in $T$.

Concatenation occurs only inside the two sides of a word equation, and lengths only inside length constraints. The alphabet $\Sigma$ is not part of a formula: assignments range over all words over $\Sigma$, including words with letters that occur in no atom.

## Depends on

- [Ordinary word equation](../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Language denoted by a regular expression](../../automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Day, Ganesh, Grewal, Konefal and Manea (Remark 1, p. 328): “The class of languages expressible in WE (as well as classes arising from logics introduced later) is dependent on the underlying alphabet Σ.” The same source (after Definition 2, p. 329): “We assume that the regular languages L are given by any of the typical representation methods: DFAs, NFAs or regular expressions. Since we do not concentrate on precise computational complexity in the current work, we can always assume that we can convert from one to the other where convenient.”

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Section 2 (word equations, and solutions as morphisms fixing the letters) and Section 2.1: Definitions 1–5 (the logics WE, WE + REG, WE + LEN and WE + LEN + REG, their semantics, and the languages they express) and Remark 1 (a fixed finite alphabet).
