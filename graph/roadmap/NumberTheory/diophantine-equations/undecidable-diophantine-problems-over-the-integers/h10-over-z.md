# Hilbert's tenth problem over the integers is undecidable

No multi-stack Turing machine decides the following predicate $H$ on natural numbers. The code $c$ must represent a valid input $(n,L)$ of Hilbert's tenth problem with integer coefficients, and its polynomial $f$ must have an integer root:

$$
\exists x\in\mathbb Z^n\quad f(x)=0.
$$

The number of variables $n$ is positive, with no upper bound on $n$ or on the degree of $f$. The term list $L$ may be empty (the zero polynomial) and may include constant terms or repeated monomials. Each term consists of exactly $n$ natural exponents in a list, paired with an integer coefficient code. Set $H(c)$ to false if $n=0$ or any exponent count is wrong.

Use the natural-number codes of pairs and lists for these inputs. For $a,b\in\mathbb N$, the pair code is $b^2+a$ if $a<b$ and $a^2+a+b$ otherwise. The empty list has code $0$ and a nonempty list has one plus the pair code of its head and tail codes. Exponents and arities code themselves; coefficient codes $2a$ and $2a+1$ denote $a$ and $-a-1$, respectively. The machine reads the resulting natural number in binary, least significant bit first, with no padding and zero represented by the empty word.

## Depends on

- [Coding of a ring by natural numbers](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/coding.md)
- [Inputs of Hilbert's tenth problem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md)
- [The polynomial of an input](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/poly.md)
- [Instances of Hilbert's tenth problem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-instance.md)
- [Yes-instances of Hilbert's tenth problem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-yes.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Binary encoding, least significant bit first](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/encode-nat-eq-cons.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some multi-stack machine has an undecidable halting set](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [The halting set of a multi-stack machine is r.e](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/re-pred-tm2-halts-on.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Lagrange's four-square theorem](../../quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Zhi-Wei Sun, [*Further Results on Hilbert's Tenth Problem*](https://arxiv.org/pdf/1704.03504v7), arXiv:1704.03504v7 (2021), §1, pp. 1–2, for the problem and its undecidability via the representation of recursively enumerable sets and substitution of sums of four squares. Journal version: *Science China Mathematics* 64 (2021), 281–306 (not read; unverified).
- Bjorn Poonen, [*Undecidable problems: a sampler*](https://arxiv.org/pdf/1204.0299v2), arXiv:1204.0299v2 (2014), §3.2, Theorem 3.2, p. 4, and §8.1, pp. 12–13, for the undecidable membership problem and the integer-root formulation; §2, Remark 2.2, p. 2, for using an effective binary representation. Book version: *Interpreting Gödel: Critical Essays*, Cambridge University Press (2014), 211–241 (not read; unverified).
- The code convention uses Mathlib v4.36.0's [integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Nat.lean#L40-L54), [pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L37-L38) and [lists](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/List.lean#L44-L46).
