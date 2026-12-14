# Dyck primes

Let $A$ be a finite set of *opening tags* and $\bar A = \{\bar a : a \in A\}$ a disjoint copy of it, the *closing tags*, $\bar a$ being the closing tag of $a$. Index the tags as $A = \{a_0, \dots, a_{k-1}\}$ and read $a_i$ as the opening bracket $(i, \mathrm{open})$ and $\bar a_i$ as the closing bracket $(i, \mathrm{close})$; the correctly parenthesized words over $A \cup \bar A$ are then the [Dyck words](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/chomsky-sch-tzenberger-theorem/is-dyck-word.md) over $k$ bracket pairs. A *Dyck prime* over $A$ is a nonempty Dyck word that is not the concatenation of two nonempty Dyck words. Write $D_A$ for the set of Dyck primes over $A$ (unlike the Dyck language $D_k$ of the linked page, $D_A$ contains only the primes) and, for $a \in A$, $D_a$ for the set of Dyck primes that begin with the letter $a$, so that $D_A$ is the union of the sets $D_a$.

## Remarks

The source defines: "A document x is well-formed if the word x is a correctly parenthesized word, that is if x is in the set of Dyck primes over A ∪ Ā. Observe that the word is a prime, so it is not a product of two well parenthesized words. Also, it is not the empty word." (Section 2, pp. 3–4), and "We denote by $D_a$ the language of Dyck primes starting with the letter a. [...] We set $D_A = \cup_{a \in A} D_a$." (Section 3, pp. 5–6).

## Depends on

- [Dyck words over $k$ bracket pairs and the Dyck language $D_k$](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/chomsky-sch-tzenberger-theorem/is-dyck-word.md)

## Sources

- J. Berstel and L. Boasson, "Formal properties of XML grammars and languages", *Acta Informatica* 38(9) (2002), pp. 649–671, doi:10.1007/s00236-002-0085-4; read as arXiv:cs/0011011v1, <https://arxiv.org/abs/cs/0011011v1>: Section 2, pp. 3–4, and Section 3, pp. 5–6 (Dyck primes and the sets $D_a$), in the numbering of that version.
