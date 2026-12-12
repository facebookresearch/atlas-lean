# Invalid Turing-machine computation histories form a linear context-free language

Consider a deterministic Turing machine $M$ with one tape and one read-write head, with state set
$Q$ (initial state $q_0$), tape alphabet $T$ containing the blank symbol and disjoint from $Q$, and
input alphabet $\Sigma \subseteq T$; $M$ accepts by halting and never prints a blank. A
*configuration* of $M$ is a word $a_1 \cdots a_i q a_{i+1} \cdots a_n \in T^*QT^*$ expressing that
$M$ is in state $q$ scanning tape symbol $a_{i+1}$, with tape inscription $a_1 \cdots a_n$ outside
blanks.

For a new symbol $\$ \notin T \cup Q$, let $\mathrm{VAL}(M)$ be the set of all words of the form

$$
w_1\$w_2^R\$w_3\$w_4^R\$\cdots\$w_{2k-1}\$ \quad\text{or}\quad w_1\$w_2^R\$w_3\$w_4^R\$\cdots\$w_{2k}^R\$,
$$

where each $w_i \in T^*QT^*$ is a configuration of $M$, $w_1$ is an initial configuration of the
form $q_0\Sigma^*$, the last configuration listed is a halting (accepting) configuration, and each
$w_{i+1}$ is the successor configuration of $w_i$. Let $\mathrm{INVAL}(M)$ be the complement of
$\mathrm{VAL}(M)$ with respect to the alphabet $T \cup Q \cup \{\$\}$.

**Theorem (Hartmanis).** A linear context-free grammar generating $\mathrm{INVAL}(M)$ can be
effectively constructed from a description of $M$.

## Remarks

The source's claims beyond the statement above. Gruber, Holzer and Rauch write: "From [9] it is
known, that a linear context-free grammar generating the language $\mathrm{INVAL}(M)$ can be
effectively constructed from a description of $M$," where their reference [9] is the Hartmanis
paper cited below; they use this fact, together with the emptiness problem for Turing machines, in
their reduction proving that [the pumping problem for context-free
grammars](the-pumping-problem-for-context-free-grammars.md) is undecidable.

## Depends on

- [Context-free languages](../../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)

## Sources

- J. Hartmanis, "Context-free languages and Turing machine computations", in *Mathematical
  Aspects of Computer Science*, Proceedings of Symposia in Applied Mathematics 19, American
  Mathematical Society, 1967, pp. 42–51; not read (no accessible copy found), cited as reference
  [9] by Gruber, Holzer and Rauch below for the construction of a linear context-free grammar
  generating $\mathrm{INVAL}(M)$.
- H. Gruber, M. Holzer and C. Rauch, "The pumping lemma for context-free languages is
  undecidable", in *Developments in Language Theory (DLT 2024)*, Lecture Notes in Computer
  Science 14791, Springer, 2024, pp. 141–155, doi:10.1007/978-3-031-66159-4_11; read in the
  authors' copy at <http://www.hermann-gruber.com/pdf/dlt-2024.pdf>: Section 3.2 (pp. 9–10), the
  definitions of configurations, $\mathrm{VAL}(M)$ and $\mathrm{INVAL}(M)$, and the citation of
  Hartmanis for the grammar construction.
