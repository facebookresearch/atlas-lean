# Brooks quasimorphism evaluation and positive scl of the basic commutator in F_2

On $F_2 = \langle a, b \rangle$, the Brooks quasimorphism $\phi_{ab}(w) = \#\{ab\} - \#\{b^{-1}a^{-1}\}$ has defect $D(\phi_{ab}) = 1 \le 3$ and homogenization $\bar{\phi}_{ab}([a, b]) = 1$, proving $\mathrm{scl}_{F_2}([a, b]) \ge 1/4 > 0$ by Bavard duality.

**Lemma.** Let $F_2 = \langle a, b \rangle$ be the free group of rank $2$, and let $\phi_{ab} = H_{ab} = h_{ab} \colon F_2 \to \mathbb{Z}$ be the alternating Brooks counting quasimorphism defined on reduced words $w \in F_2$ by

$$
\phi_{ab}(w) = \#\{\text{occurrences of } ab \text{ in } w\} - \#\{\text{occurrences of } b^{-1}a^{-1} \text{ in } w\}.
$$

Then:

1. $\phi_{ab}$ has defect $D(\phi_{ab}) = 1 \le 3$, and its homogenization $\bar{\phi}_{ab} \in Q^h(F_2)$ satisfies $D(\bar{\phi}_{ab}) \le 2$.
2. For the commutator $[a, b] = a b a^{-1} b^{-1}$ and every integer $n \ge 1$, the word $[a, b]^n = (a b a^{-1} b^{-1})^n$ is freely reduced and contains exactly $n$ occurrences of $ab$ and $0$ occurrences of $b^{-1}a^{-1}$; hence $\phi_{ab}([a, b]^n) = n$ and

    $$
    \bar{\phi}_{ab}([a, b]) = \lim_{n \to \infty} \frac{\phi_{ab}([a, b]^n)}{n} = 1.
    $$

3. Because $\bar{\phi}_{ab}([a, b]) = 1 \neq 0$ while every homomorphism $F_2 \to \mathbb{R}$ vanishes on $[F_2, F_2]$, we have $\bar{\phi}_{ab} \notin \mathrm{Hom}(F_2, \mathbb{R})$ and $D(\bar{\phi}_{ab}) > 0$; hence Bavard's duality theorem gives

    $$
    \mathrm{scl}_{F_2}([a, b]) \ge \frac{|\bar{\phi}_{ab}([a, b])|}{2\,D(\bar{\phi}_{ab})} \ge \frac{1}{4} > 0.
    $$

**Proof.** Because $a \neq b$, the word $ab$ has no nontrivial self-overlap, so $\phi_{ab} = H_{ab} = h_{ab}$. By the Brooks defect bound theorem, $D(\phi_{ab}) = 1 \le 3$, and by the homogenization theorem, $D(\bar{\phi}_{ab}) \le 2 D(\phi_{ab}) = 2$. In $[a, b] = a b a^{-1} b^{-1}$, no adjacent letters are inverses, and the boundary pair $b^{-1} a$ across powers is also reduced, so $[a, b]^n$ is freely reduced of length $4n$. Its length-$2$ contiguous subwords are $ab$ ($n$ times), $b a^{-1}$ ($n$ times), $a^{-1} b^{-1}$ ($n$ times), and $b^{-1} a$ ($n - 1$ times); none equals $b^{-1} a^{-1}$. Thus $\phi_{ab}([a, b]^n) = n$, yielding $\bar{\phi}_{ab}([a, b]) = 1$. Since $[a, b] \in [F_2, F_2]$, any homomorphism $F_2 \to \mathbb{R}$ annihilates $[a, b]$, so $\bar{\phi}_{ab} \in Q^h(F_2) \setminus \mathrm{Hom}(F_2, \mathbb{R})$ and $0 < D(\bar{\phi}_{ab}) \le 2$. Applying Bavard's duality theorem gives $\mathrm{scl}_{F_2}([a, b]) \ge 1 / (2 \cdot 2) = 1/4 > 0$.

## Depends on

- [Brooks counting quasimorphisms on free groups](brooks-counting-quasimorphism-on-free-groups.md)
- [Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)

## Proof depends on

- [Defect bounds for Brooks counting quasimorphisms](brooks-counting-quasimorphism-defect-bound.md)
- [Homogenization of a quasimorphism](homogenization-of-a-quasimorphism.md)
- [Bavard's duality theorem](bavard-duality-theorem.md)

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Proposition 2.30(3), Corollary 2.59, and Theorem 2.70.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 2, Section 2.6.
- Robert Brooks, *Some remarks on bounded cohomology*, in *Riemann Surfaces and Related Topics: Proceedings of the 1978 Stony Brook Conference*, Ann. of Math. Stud. 97, Princeton Univ. Press (1981), 53–64.
