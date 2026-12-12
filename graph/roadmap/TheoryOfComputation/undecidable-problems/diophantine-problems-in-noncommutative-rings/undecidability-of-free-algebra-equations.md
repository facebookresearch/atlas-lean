# Undecidability of equations in a free associative algebra

Let $K$ be any field, $K_0$ its prime subfield, and $A$ a nonempty finite or countable alphabet with effectively named letters. There is no algorithm that decides whether a given noncommutative polynomial equation with coefficients in $K_0\langle A\rangle$ has a solution in the free associative unital algebra $K\langle A\rangle$. It suffices to allow coefficients in $K_0\langle A_0\rangle$ for a fixed nonempty finite subset $A_0\subseteq A$. This includes the case of a single letter; it does not require the field $K$ itself to have a computable presentation.

## Proof sketch

Choose a letter $a\in A_0$. Its centralizer gives the polynomial ring $K[a]$ inside the free algebra, with membership expressed by $ua=au$. In characteristic zero the polynomial Pell equation interprets integer arithmetic in that ring. The negative answer to Hilbert’s tenth problem over the integers comes from the Davis–Putnam–Robinson–Matiyasevich theorem and an undecidable recursively enumerable halting set, with nonnegative integer witnesses represented by four squares. In characteristic $p>0$, Garcia-Fritz and Pasten’s theorem gives undecidability directly for finite polynomial systems over $K[t]$ with coefficients in $\mathbb F_p[t]$.

Interpretations compose, and their effective translations give finite systems. The degree-parity construction combines the translated system into one equation using the same letter $a$. For equations over a finite subalphabet the retraction that fixes its letters and sends the other letters to zero preserves solvability.

## Depends on

- [Equations over a free associative algebra](equations-over-a-free-associative-algebra.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The centralizer of a free generator](centralizer-of-a-free-generator.md)
- [Integer arithmetic in a polynomial ring of characteristic zero](integer-arithmetic-in-a-polynomial-ring.md)
- [Undecidability of polynomial systems in positive characteristic](positive-characteristic-polynomial-equations.md)
- [Interpretations by equations compose](composition-of-interpretations-by-equations.md)
- [An interpretation by equations translates finite systems](translation-of-finite-systems-by-equations.md)
- [Combining two equations in a free associative algebra](combining-free-algebra-equations.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Lagrange’s four-square theorem](../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)
- [An undecidable halting set](../../computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Sources

- O. Kharlampovich and A. Myasnikov, [“Equations in algebras”](https://doi.org/10.1142/S0218196718400064), *International Journal of Algebra and Computation* 28 (2018), 1517–1533; §1 (the prime-subfield coefficient convention); §2, Lemmas 2–4; §4, Lemma 6 and Theorems 5–6; and §6.1, proof of Theorem 10 (retraction onto a finite subalphabet) of [arXiv:1606.03617v2](https://arxiv.org/pdf/1606.03617v2).
- N. Garcia-Fritz and H. Pasten, [“Uniform positive existential interpretation of the integers in rings of entire functions of positive characteristic”](https://doi.org/10.1016/j.jnt.2015.04.018), *Journal of Number Theory* 156 (2015), 368–393; [arXiv:1411.7109v1](https://arxiv.org/pdf/1411.7109v1), §1 and Theorem 1.4, for the positive-characteristic polynomial systems.
