# Class automata on data words

A finite data word consists of a word $w=w_1\cdots w_n$ over a finite alphabet $\Sigma$ and an equivalence relation $\sim$ on its positions $1,\ldots,n$. Here $n\geq 1$. Positions are equivalent when they carry the same value from an infinite data domain. A *data class* is an equivalence class of positions, not a set of positions with the same letter.

A *class automaton* has a finite work alphabet $\Gamma$, a nondeterministic letter-to-letter finite-state transducer $f$ from $\Sigma$ to $\Gamma$, and a finite automaton over $\Gamma\times\{0,1\}$ recognizing a regular language $C$, the *class condition*. The transducer reads only $w$; its possible outputs $v\in f(w)$ have one work letter per input position. For a class $X$, let $v\otimes X$ have letter $(v_i,1)$ at each $i\in X$ and $(v_i,0)$ elsewhere. The class automaton accepts $(w,\sim)$ exactly when

$$
\exists v\in f(w)\quad \forall X\text{ a class of }\sim,\quad v\otimes X\in C.
$$

One output must work for all classes. For example, for output $abc$ and class $X=\{1,3\}$, the class condition reads $(a,1)(b,0)(c,1)$, including the letter $b$ outside the class.

## Depends on

- [Data words (in the definition of register automata)](../../../regular-languages/register-automata-on-data-words/register-automata-on-data-words.md)
- [Finite-state transducers](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and S. Lasota, [“An extension of data automata that captures XPath”](https://doi.org/10.2168/LMCS-8(1:5)2012), *Logical Methods in Computer Science* 8(1:5), 2012, §§2–3, pp. 3–5: data equality, marking a class, words as paths, and acceptance.
- Z. Wu, [“A Decidable Extension of Data Automata”](https://doi.org/10.4204/EPTCS.54.9), *EPTCS* 54, 2011, §2, p. 118: the word convention, the word automaton, and the marked $abc$ example.
