# Recursive path ordering for LCTRSs

Fix a many-sorted signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$ with value constants $\mathcal{V}\!al = \bigcup_\iota \mathcal{V}\!al_\iota \subseteq \mathcal F_{th}$ (satisfying $\mathcal F_{te} \cap \mathcal F_{th} \subseteq \mathcal{V}\!al$), carrier sets $\mathcal I_\iota$ for the theory sorts $\iota$, and an interpretation $\mathcal J$ mapping ground logical terms to elements of $\mathcal I_\iota$ (bijectively on $\mathcal{V}\!al_\iota$), as on [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md). Let $\mathcal V$ be the set of variables and $\mathcal T(\mathcal F, \mathcal V)$ the set of well-sorted terms over $\mathcal F$ and $\mathcal V$.

Assume given:

- for every theory sort $\iota$ (each sort occurring in $\mathcal F_{th}$), a well-founded strict [partial ordering](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) $>_\iota$ on $\mathcal I_\iota$ (an irreflexive, transitive relation with no infinite descending chain);
- a well-founded strict partial ordering $\triangleright$ on $\mathcal F_{te} \setminus \mathcal F_{th}$, called the *precedence*.

For terms $s, t \in \mathcal T(\mathcal F, \mathcal V)$ and a constraint $\varphi$, the *recursive path ordering* relations $s \succsim t\ [\varphi]$ and $s \succ t\ [\varphi]$ are defined mutually inductively as the least relations closed under the following rules:

1. $s \succsim t\ [\varphi]$ holds if one of the following holds:
   - (a) $s, t \in \mathcal T(\mathcal F_{th}, \mathrm{Var}(\varphi))$ have the same theory sort $\iota$, and for every substitution $\gamma$ mapping every variable in $\mathrm{Var}(\varphi)$ to a value with $[\![ \varphi\gamma ]\!] = \top$, either $[\![ s\gamma ]\!] = [\![ t\gamma ]\!]$ or $[\![ s\gamma ]\!] >_\iota [\![ t\gamma ]\!]$;
   - (b) $s = f(s_1, \ldots, s_n)$ and $t = f(t_1, \ldots, t_n)$ with $f \in \mathcal F_{te} \setminus \mathcal F_{th}$ and $s_i \succsim t_i\ [\varphi]$ for every $i \in \{1, \ldots, n\}$;
   - (c) $s \succ t\ [\varphi]$, or $s = t$ and $s \in \mathcal V$.
2. $s \succ t\ [\varphi]$ holds if one of the following holds:
   - (a) $s, t \in \mathcal T(\mathcal F_{th}, \mathrm{Var}(\varphi))$ have the same theory sort $\iota$, and for every substitution $\gamma$ mapping every variable in $\mathrm{Var}(\varphi)$ to a value with $[\![ \varphi\gamma ]\!] = \top$, $[\![ s\gamma ]\!] >_\iota [\![ t\gamma ]\!]$;
   - (b) $s = f(s_1, \ldots, s_n)$ with $f \in \mathcal F_{te} \setminus \mathcal F_{th}$ and one of:
     - (i) $s_i \succsim t\ [\varphi]$ for some $i \in \{1, \ldots, n\}$;
     - (ii) $t = g(t_1, \ldots, t_m)$ with $g \in \mathcal F_{th}$ or $f \triangleright g$, and $s \succ t_j\ [\varphi]$ for every $j \in \{1, \ldots, m\}$;
     - (iii) $t = f(t_1, \ldots, t_n)$, $s_i \succsim t_i\ [\varphi]$ for every $i \in \{1, \ldots, n\}$, and $s_i \succ t_i\ [\varphi]$ for at least one $i \in \{1, \ldots, n\}$;
     - (iv) $t \in \mathrm{Var}(\varphi)$.

In rules 1(b) and 2(b)(ii), when the arity $n$ or $m$ is $0$ (a constant symbol), the universal condition over $\{1, \ldots, 0\}$ holds vacuously. In rules 2(b)(i) and 2(b)(iii), when $n = 0$, the existential condition over $\{1, \ldots, 0\}$ fails. In rules 1(a) and 2(a), when $\varphi$ is unsatisfiable (no value substitution $\gamma$ satisfies $[\![ \varphi\gamma ]\!] = \top$), the universal condition holds vacuously.

## Depends on

- [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md)
- [Partially ordered set](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 3, p. 5 (validity of constraints), Section 4, p. 9 (validity of implication), Section 6.2, p. 15 (the recursive path ordering, rules 1 and 2), and Appendix A.3, Lemma 9, p. 26 (semantic reading of clauses 1(a) and 2(a)).
- S. Winkler and A. Middeldorp, "Completion for Logically Constrained Rewriting", in H. Kirchner (ed.), *3rd International Conference on Formal Structures for Computation and Deduction (FSCD 2018)*, Leibniz International Proceedings in Informatics 108, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2018, pp. 30:1–30:18, [doi:10.4230/LIPIcs.FSCD.2018.30](https://doi.org/10.4230/LIPIcs.FSCD.2018.30); read in the publisher's PDF, whose page numbers are used: Section 3, Definition 10, p. 30:5.
