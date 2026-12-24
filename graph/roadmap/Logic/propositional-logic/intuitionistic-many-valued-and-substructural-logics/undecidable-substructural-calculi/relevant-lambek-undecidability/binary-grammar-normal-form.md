# A binary normal form for unrestricted grammar reachability

**Theorem.** Let $G$ be an unrestricted grammar with finite terminal alphabet $\Sigma$ and start symbol $S$. Let $A$ consist of the terminals, $S$ and all nonterminals occurring in the productions of $G$. Either side of a production may be empty. Write $u\Rightarrow_G^* v$ for derivability in zero or more steps and $L(G)$ for the terminal language of $G$.

There is a grammar $H$ over $\Sigma$ with a finite set $B$ of nonterminals, an injection $i:A\to B$ and a symbol $d\in B\setminus i(A)$ with the following properties:

- The start symbol of $H$ is $i(S)$. Every production has the form $X\to YZ$ or $YZ\to X$, where $X,Y,Z$ are single symbols and only nonterminals occur on the left.
- The language is $L(H)=L(G)\setminus\{\varepsilon\}$, where $\varepsilon$ denotes the empty word.
- Let $c(\varepsilon)=d$ and $c(a_1\cdots a_n)=i(a_1)\cdots i(a_n)$ for $n\ge 1$. For all $u,v\in A^*$, including the empty word,

    $$
    u\Rightarrow_G^* v \quad\Longleftrightarrow\quad c(u)\Rightarrow_H^* c(v).
    $$

## Depends on

- [Unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md)
- [Language of an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md)

## Proof depends on

- [One rewriting step of a grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/rewrites.md)
- [Rewriting systems with nonempty sides](../../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md)

## Expansion

Both missing results concern finite alphabets and productions with nonempty sides and only nonterminals on the left:

- A grammar of this kind satisfying the stated language and coding conditions without the binary restriction.
- A binary normal form for every grammar of this kind that retains the start symbol and terminals and preserves and reflects derivability between words over the original symbols.

## Sources

- For the definition of binary grammars and their generation of empty-word-free recursively enumerable languages: M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, arXiv:1601.06303v4, §3, binary grammar definition and footnote 1, p. 7 (not read; unverified).
- W. Buszkowski, "Lambek Calculus with Nonlogical Axioms", in *Language and Grammar*, CSLI Lecture Notes 168, 77–93, 2005. Author's copy, §3, pp. 11–12 (binary grammars with lexical rules and their generation of empty-word-free r.e. languages, cited as [3] by Kanovich, Kuznetsov and Scedrov) (not read; unverified).

The coding equivalence $u\Rightarrow_G^* v \Longleftrightarrow c(u)\Rightarrow_H^* c(v)$ with the injection $i$ and the symbol $d$ for the empty word is derived here.
