# Surfaces of a language over a set of tags

Let $A$ be a finite set of opening tags, with closing tags $\bar A$ and the sets $D_a$ of [Dyck primes](dyck-primes.md) beginning with $a \in A$, and let $L$ be a language over $A \cup \bar A$. For $a \in A$, let $F_a(L)$ be the set of words of $D_a$ that are factors of words of $L$: a word $w$ lies in $F_a(L)$ when $w \in D_a$ and $x w y \in L$ for some words $x, y$ over $A \cup \bar A$. Every $w \in D_a$ factors uniquely as $w = a\, u_1 u_2 \cdots u_n\, \bar a$ with $n \ge 0$ and $u_i \in D_{a_i}$, $a_i \in A$, for $i = 1, \dots, n$; the *trace* of $w$ is the word $a_1 a_2 \cdots a_n \in A^*$, which is empty when $w = a \bar a$. The *surface* of $a$ in $L$ is the set $S_a(L) \subseteq A^*$ of the traces of the words of $F_a(L)$.

## Remarks

The source defines, for a set $L$ of Dyck primes: "We denote by F (L) the set of factors of L, and we set $F_a(L) = D_a \cap F(L)$ for each letter a ∈ A." and "Let w be a Dyck prime in $D_a$. It has a unique factorization $w = a u_{a_1} u_{a_2} \cdots u_{a_n} \bar a$ with $u_{a_i} \in D_{a_i}$ for i = 1, . . . , n. The trace of the word w is defined to be the word $a_1 a_2 \cdots a_n \in A^*$. [...] The surface of a ∈ A in L is the set $S_a(L)$ of all traces of words in $F_a(L)$." (Section 3, pp. 6–7). The page defines $F_a(L)$ and $S_a(L)$ by the same formulas for every language $L$ over $A \cup \bar A$, as the characterization of XML-languages uses them.

## Depends on

- [Dyck primes](dyck-primes.md)

## Sources

- J. Berstel and L. Boasson, "Formal properties of XML grammars and languages", *Acta Informatica* 38(9) (2002), pp. 649–671, doi:10.1007/s00236-002-0085-4; read as arXiv:cs/0011011v1, <https://arxiv.org/abs/cs/0011011v1>: Section 3, pp. 6–7 (well-formed factors, traces and surfaces), in the numbering of that version.
