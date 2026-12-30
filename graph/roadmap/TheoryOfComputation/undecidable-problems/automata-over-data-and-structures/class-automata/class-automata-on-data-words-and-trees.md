# Class automata on data words and trees

A *data word* over a finite alphabet $\Sigma$ is a pair $(w,\sim)$ with $w\in\Sigma^*$ and an equivalence relation $\sim$ on the positions of $w$. A *data tree* is the corresponding pair $(t,\sim)$ in which $t$ is a finite nonempty rooted ordered tree, with no fixed bound on the number of children of a node, and $\sim$ is an equivalence relation on its nodes. The equivalence classes are the *data classes*.

A *class automaton* has input alphabet $\Sigma$, finite work alphabet $\Gamma$, a nondeterministic letter-to-letter transducer $f$ from $\Sigma$ to $\Gamma$, and a regular language $L$ over $\Gamma\times\{0,1\}$ called its *class condition*. For words, the transducer is a regular word language over $\Sigma\times\Gamma$, interpreted as a relation on pairs of words of the same length. For trees, it is a regular tree language over that product alphabet, interpreted as a relation on pairs of trees of the same ordered shape. The class condition is a regular word language or regular tree language, respectively.

For an input $(t,\sim)$, where $t$ denotes the underlying word or tree, write $f(t)$ for the set of outputs related to $t$ by the transducer. For an output $s\in f(t)$ and a class $X$ of $\sim$, let $s\otimes X$ be the word or tree obtained by pairing each output label with $1$ at the positions or nodes in $X$, and with $0$ everywhere else. The automaton accepts $(t,\sim)$ if there exists a single $s\in f(t)$ such that $s\otimes X\in L$ for every data class $X$. For the empty word, the class checks are vacuous, but the transducer must still admit an output.

## Remarks

The source's claims beyond the statement above.

On words, a data automaton instead applies its regular class condition to the output subsequence at the positions in $X$. A class automaton can also inspect the labels at the positions marked $0$. (Bojańczyk and Lasota, §3, “Comparison to data automata”)

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)

## Sources

- Mikołaj Bojańczyk and Sławomir Lasota, [An extension of data automata that captures XPath](https://arxiv.org/html/1201.0597v2), *Logical Methods in Computer Science* 8(1), article 5, 2012. Section 2, “Trees,” “Regular tree languages and transducers,” and “Data trees”; Section 3, the definition of class automata and “Comparison to data automata.”
