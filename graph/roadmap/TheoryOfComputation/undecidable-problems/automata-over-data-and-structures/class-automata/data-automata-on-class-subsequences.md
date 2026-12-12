# Data automata test the class subsequence

A *data automaton* on finite data words is the restriction of a class automaton in which the test sees only positions of the current class. It has a nondeterministic letter-to-letter finite-state transducer $f$ from a finite input alphabet $\Sigma$ to a finite work alphabet $\Gamma$, and a finite automaton recognizing a language $K\subseteq\Gamma^*$. An input is a finite word $w$ with a partition of its positions into classes of equal data value. The automaton accepts it if some output $v\in f(w)$ satisfies

$$
 v|_X\in K\qquad\text{for every data class }X.
$$

Here $v|_X$ retains the output letters at positions of $X$ in their original order and deletes all other positions. Thus the test receives a word over $\Gamma$, not a word over $\Gamma\times\{0,1\}$ with the other positions still visible.

## Depends on

- [Class automata on data words](class-automata-on-data-words.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and S. Lasota, [“An extension of data automata that captures XPath”](https://doi.org/10.2168/LMCS-8(1:5)2012), *Logical Methods in Computer Science* 8(1:5), 2012, §3, p. 5, “Comparison to data automata”; the model is due to Bojańczyk, David, Muscholl, Schwentick and Segoufin.
- Z. Wu, [“A Decidable Extension of Data Automata”](https://doi.org/10.4204/EPTCS.54.9), *EPTCS* 54, 2011, §2, p. 118, definition of acceptance by a data automaton.
