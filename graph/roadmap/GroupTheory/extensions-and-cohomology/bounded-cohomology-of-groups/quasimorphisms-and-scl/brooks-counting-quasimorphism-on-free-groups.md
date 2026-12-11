# Brooks counting quasimorphisms on free groups

For a nonempty reduced word $w$ in a free group $F(S)$, the Brooks big counting function $H_w(u)$ counts possibly overlapping occurrences of $w$ minus $w^{-1}$ in the reduced form of $u$, and the small counting function $h_w(u)$ counts disjoint occurrences.

**Definition (Brooks, 1981; Calegari, 2009).** Let $F = F(S)$ be a free group on a generating set $S$, and represent every element $u \in F$ uniquely as a reduced word in the alphabet $S \cup S^{-1}$. Let $w \in F \setminus \{1\}$ be a nonempty reduced word with formal inverse $w^{-1}$.

1. Let $C_w(u)$ be the number of copies of $w$ occurring as a contiguous subword of the reduced word $u$ (allowing overlaps), and let $c_w(u)$ be the maximum number of pairwise non-overlapping copies of $w$ occurring as contiguous subwords of $u$.
2. The **big Brooks counting function** $H_w \colon F \to \mathbb{Z}$ and the **small Brooks counting function** $h_w \colon F \to \mathbb{Z}$ are defined by

    $$
    H_w(u) = C_w(u) - C_{w^{-1}}(u), \qquad h_w(u) = c_w(u) - c_{w^{-1}}(u).
    $$

    When $w$ has no nontrivial self-overlap (a proper nonempty prefix equal to a suffix), $C_w(u) = c_w(u)$ for every reduced word $u$, so $H_w = h_w$.

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof depends on

None.

## Sources

- Robert Brooks, *Some remarks on bounded cohomology*, in *Riemann Surfaces and Related Topics: Proceedings of the 1978 Stony Brook Conference*, Ann. of Math. Stud. 97, Princeton Univ. Press (1981), 53–64.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Section 2.3.2, Definition 2.25.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Section 2.6.
