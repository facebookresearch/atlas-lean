# The equational theory of an instance of the word problem for monoids

An *instance* of the word problem for monoids consists of a finite alphabet $G = \{g_1, \dots, g_n\}$, a list of pairs $(u_1, v_1), \dots, (u_k, v_k)$ of words over $G$ and two words $u$, $v$ over $G$; any of these words may be empty. The instance *holds* if $u$ and $v$ are equal in the monoid presented by the generators $G$ and the relations $u_i = v_i$, whose word problem is the word problem of a Thue system, as for every [finite monoid presentation](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md): with $R$ the list of [rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md) $(u_1, v_1), \dots, (u_k, v_k)$, the triple $(R, u, v)$ is a yes-instance of the [word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md), that is, $u$ and $v$ are related by the reflexive, symmetric and transitive closure of [one-step rewriting](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md) by $R$.

For a word $w = g_{j_1} g_{j_2} \cdots g_{j_p}$ over $G$ and a term $s$, $w(s)$ is the term $g_{j_1}(g_{j_2}(\cdots g_{j_p}(s) \cdots))$, and $w(s) = s$ when $w$ is empty. The *theory of the instance* is the [equational theory](linear-regular-equational-theories.md) $T$ whose language has the letters of $G$ and one further symbol $\alpha$ as unary function symbols and one binary function symbol $m$, and no other symbols, and whose axioms are the equations in context

$$
u_i(x_1) = v_i(x_1) : \vec x_1 \quad (i = 1, \dots, k), \qquad (5)
$$

$$
m(u(\alpha(x_1)), x_2) = m(v(\alpha(x_2)), x_1) : \vec x_2 . \qquad (6)
$$

## Remarks

The source states: "The word problem for monoids is undecidable; (cf. [M], [P]). We shall show that it reduces to our problem." and writes an instance as "$\bigwedge_{i \in n} u_i = v_i \vdash u = v$ (2) where $u_i, v_i, u, v$ are words over a finite alphabet" (p. 3). It defines: "Let us fix an instance of the word problem for monoids. Let $u_i, v_i, u, v$ words over the alphabet $G = \{g_1, \dots, g_n\}$, for $i \in m$. The problem is to decide whether (2) holds true. We define an equational theory $T$ corresponding to this problem. The alphabet of $T$ consists of unary symbols from $G$ and additionally one unary symbol $\alpha$ and one binary symbol $m$. If $w = g_{k_1} \dots g_{k_m}$ is a word over $G$ then $w(x)$ denotes the corresponding term $g_{k_1} \dots g_{k_m}(x)$ of $T$. The axioms of $T$ are $u_i(x_1) = v_i(x_1)$ for $i \in m$ (5) and moreover $m(u\alpha(x_1), x_2) = m(v\alpha(x_2), x_1)$ (6)" (p. 4), and says of (2), in Lemma 3.3, "where $\vdash$ on the left is the consequence relation in the theory of monoids" (p. 4). The page writes condition (2) as equivalence under the Thue system of the pairs $(u_i, v_i)$, numbers the pairs $1, \dots, k$, and writes $u(\alpha(x_1))$ for the source's $u\alpha(x_1)$.

## Depends on

- [Linear-regular equational theories](linear-regular-equational-theories.md)
- [Rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md)
- [The word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [One-step rewriting](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md)

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, p. 3 (instances of the word problem, condition (2)) and p. 4 (the theory $T$, equations (5) and (6), and Lemma 3.3 on the meaning of $\vdash$ in (2)).
