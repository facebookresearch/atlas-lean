# Largest perfect subtrees and Π¹₁ comprehension

Over $\mathsf{RCA}_0$, $\Pi^1_1\text{-}\mathsf{CA}_0$ is equivalent to the following
principle $P$. For every tree $T\subseteq\mathbb N^{<\mathbb N}$ there is a perfect
subtree $K\subseteq T$ such that

$$
\forall S\,\bigl(S\text{ is a perfect subtree of }T\ \to\ S\subseteq K\bigr).
$$

Trees are prefix-closed sets of finite string codes. Perfection requires two incompatible
extensions in the subtree for every node. The empty subtree qualifies, and $T$ itself
need not be infinite. The conclusion requires a **greatest** subtree under inclusion,
not just one with no strictly larger perfect extension in $T$.

More precisely, $\Pi^1_1\text{-}\mathsf{CA}_0$ proves $P$, and $\mathsf{RCA}_0+P$
proves every axiom of $\Pi^1_1\text{-}\mathsf{CA}_0$, including comprehension for
$\Pi^1_1$ formulas with parameters.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Recursive comprehension: RCA₀](rca.md)
- [Trees on the natural numbers and their paths](trees.md)
- [Comprehension for universal set quantifiers: Π¹₁-CA₀](pi11-ca.md)

## Proof depends on

- [Arithmetical comprehension: ACA₀](aca.md)
- [Ranges of functions and arithmetical comprehension](ranges.md)

## Expansion

For the reversal, separate the recovery of arithmetical comprehension from the step
coding $\Pi^1_1$ predicates by well-founded trees. Specify a uniform tree construction
with the allowed parameters and justify it in the system available at that step. The
[lightface normal form](../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/kleene-pi-one-one-normal-form.md)
for the full standard model does not by itself supply that formalized version.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definitions I.6.5–I.6.6,
  §I.6, p. 22 (largest perfect subtree), Theorem I.9.4(1) and §I.13, pp. 47 and 50
  (range characterization and tree normal form in $\mathsf{ACA}_0$).
