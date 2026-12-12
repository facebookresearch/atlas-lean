# Characterization of XML-languages by contexts and surfaces

A language over a set of tags is an XML-language exactly when it consists of Dyck primes beginning with one tag, its well-formed factors beginning with the same tag are interchangeable, and its surfaces are regular.

Let $A$ be a nonempty finite set of opening tags, with closing tags $\bar A$ and the sets $D_a$ of [Dyck primes](dyck-primes.md) beginning with $a \in A$. For a language $L$ over $A \cup \bar A$ and a word $w$, the set of *contexts* of $w$ in $L$ is $C_L(w) = \{(x, y) : x w y \in L\}$, where $x$ and $y$ range over the words over $A \cup \bar A$. Let $F_a(L)$ be the set of factors of words of $L$ that lie in $D_a$ and $S_a(L)$ the [surface](surfaces.md) of $a$ in $L$.

**Theorem (Berstel and Boasson).** A language $L$ over $A \cup \bar A$ is an [XML-language](xml-grammars-and-xml-languages.md) over $A$ if and only if

1. $L \subseteq D_\alpha$ for some $\alpha \in A$;
2. $C_L(w) = C_L(w')$ for every $a \in A$ and all $w, w' \in F_a(L)$;
3. the surface $S_a(L)$ is a regular language over $A$ for every $a \in A$.

## Remarks

The source states: "Theorem 4.4 A language L over A ∪ Ā is an XML-language if and only if (i) $L \subset D_\alpha$ for some α ∈ A, (ii) for all a ∈ A and $w, w' \in F_a(L)$, one has $C_L(w) = C_L(w')$, (iii) the set $S_a(L)$ is regular for all a ∈ A." (Section 4, p. 11), where "we define the set of contexts in L of a word w as the set $C_L(w)$ of pairs of words (x, y) such that xwy ∈ L." (p. 10).

## Depends on

- [Dyck primes](dyck-primes.md)
- [XML-grammars and XML-languages](xml-grammars-and-xml-languages.md)
- [Surfaces of a language over a set of tags](surfaces.md)

## Proof depends on

None.

## Sources

- J. Berstel and L. Boasson, "Formal properties of XML grammars and languages", *Acta Informatica* 38(9) (2002), pp. 649–671, doi:10.1007/s00236-002-0085-4; read as arXiv:cs/0011011v1, <https://arxiv.org/abs/cs/0011011v1>: Section 3, Lemma 3.3 and Corollary 3.4, pp. 6–7, and Section 4, Lemma 4.1, p. 10, and Theorem 4.4 and its proof, pp. 10–12, in the numbering of that version.
