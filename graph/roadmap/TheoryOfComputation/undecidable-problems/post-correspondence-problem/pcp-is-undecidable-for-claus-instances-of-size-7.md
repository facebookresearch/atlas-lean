# The Post correspondence problem is undecidable for Claus instances of size 7

The Post correspondence problem stays undecidable for Claus instances with seven pairs, and so does the restricted form that asks for a solution starting with the first pair and ending with the last; even six of the seven pairs and one word of the first pair can be fixed.

An instance of the [Post correspondence problem](pcp.md) is given here by two morphisms $h, g \colon \Sigma^* \to \Gamma^*$, and asks for a nonempty word $w$ with $h(w) = g(w)$; its *size* is $\lvert\Sigma\rvert$. Let $\Gamma = \{a, b\}$, $d = aba$ and $A = ab^2 b^* a$. An instance with $\Sigma = \{b_1, \dots, b_n\}$ and $h, g \colon \Sigma^* \to (abb^*a)^*$ is a *Claus instance* if

$$
h(b_i) \in (dA)^* \ (i < n), \qquad h(b_n) = dd, \qquad g(b_1) = d, \qquad g(b_i) \in (Ad)^* \ (1 < i < n), \qquad g(b_n) \in (Ad)^+ d .
$$

The *restricted problem* for a Claus instance asks whether it has a solution $b_1 u b_n$ with $u$ a word over $\{b_2, \dots, b_{n-1}\}$.

**Theorem (Halava, Harju and Hirvensalo, after Claus).**

1. If some semi-Thue system with $n$ rules has an undecidable individual word problem, then the Post correspondence problem is undecidable for Claus instances of size $n + 4$ (Theorem 4 of the source, through construction (2.1)).
2. The Post correspondence problem is undecidable for Claus instances of size $7$ (Theorem 5), and so is the restricted problem: no algorithm decides whether a given Claus instance $h, g \colon \{b_1, \dots, b_7\}^* \to \Gamma^*$ has a solution $b_1 u b_7$ with $u \in \{b_2, \dots, b_6\}^*$ (the source notes that Theorem 5 also proves its Theorem 2).
3. There are a word $v_1 \in \Gamma^*$ and six pairs $(u_2, v_2), \dots, (u_7, v_7) \in \Gamma^* \times \Gamma^*$ such that it is undecidable, for a given word $u_1 \in \Gamma^*$, whether $u_1 u_{i_2} \cdots u_{i_m} u_7 = v_1 v_{i_2} \cdots v_{i_m} v_7$ for some $i_2, \dots, i_m \in \{2, \dots, 6\}$; for the words $u_1 = h(c)$ that construction (2.1) produces, the instance with $h(b_i) = u_i$ and $g(b_i) = v_i$ is a Claus instance (Theorem 6).

## Depends on

- [The Post correspondence problem](pcp.md)
- [Derivations in a string rewriting system](../string-rewriting-systems/derives.md)
- [Decidability by multi-stack machines](../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A three-rule semi-Thue system has an undecidable individual word problem](../string-rewriting-systems/a-three-rule-semi-thue-system-has-undecidable.md)

## Remarks

The source's version.

Halava, Harju and Hirvensalo, Section 2, Lemma 1: "Let $(h, g)$ be a Claus instance, where $h, g : \{b_1, b_2, \dots, b_n\}^* \to \Gamma^*$. Then the set of all nonempty solutions of $(h, g)$ is …" (formulas elided; stated below): $\{b_1 w b_n \mid w \in \{b_2, \dots, b_{n-1}\}^*,\ h(b_1wb_n) = g(b_1wb_n)\}^+$. This claim does not hold when some $b_i$ with $1 < i < n$ has empty images under $h$ and $g$; see the description for a counterexample. After (2.2): "By Lemma 1, the minimal solutions (i.e., those that are not catenation of shorter solutions) of the instance $(h,g)$ are of the form $cwe$". Before Theorem 5: "For Claus instances we have the following consequence of Theorem 3. This result also proves Theorem 2."

## Expansion

A good expansion links pages for the results that the items rest on: Claus's construction (2.1), which builds a Claus instance from a semi-Thue system $T = (\{a, b\}, R)$, an input word $w$ and a fixed word $w_0$, with the form of the minimal solutions of its instances stated after (2.2) and quoted in the Remarks; Theorem 4 of the source, "If there is a semi-Thue system with $n$ rules having an undecidable individual word problem, then the PCP is undecidable for Claus instances of size $n + 4$."; and Theorem 3 of the source, due to Matiyasevich and Sénizergues, "There exists a 3-rule semi-Thue system with undecidable individual word problem."

## Sources

- V. Halava, T. Harju and M. Hirvensalo, "Undecidability Bounds for Integer Matrices Using Claus Instances", *International Journal of Foundations of Computer Science* 18(5) (2007), pp. 931–948, doi:10.1142/S0129054107005066; read in the authors' copy at <https://users.utu.fi/harju/articles/HHH_ClausInst.pdf>: the definition of Claus instances, Lemma 1, Theorems 4, 5 and 6 and the construction (2.1) in Section 2, in the numbering of that copy. The definition there writes "$h(b_i) \in (dA)^*$ with $h(b_n) = dd$" and "$g(b_i) \in (Ad)^*$ with $g(b_1) = d$"; the page reads the membership conditions as applying to the other letters.
