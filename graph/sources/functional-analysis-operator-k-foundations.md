# Sources for noncommutative index foundations

The tables identify editions, source passages and the mathematical clauses they support.
Deductions from those clauses are recorded separately from printed assertions.

## Atkinson scope

John B. Conway, *A Course in Functional Analysis*, second edition,
Springer, 1990, Graduate Texts in Mathematics 96, XI §2
Definition 2.1, Theorem 2.3 and Corollary 2.4 give the compact-parametrix
criterion for bounded operators between two arbitrary complex Hilbert
spaces. XI §3, equation (3.1), gives the kernel-minus-adjoint-kernel index.

The common-parametrix formulation is a source-identification deduction:
from $LT=I+K_0$ and $TR=I+K_1$,
$L-R=K_0R-LK_1$ is compact. The closed-range cokernel is
$\ker T^*$. The endomorphism Calkin formulation and the finite-dimensional
or zero-space cases use the same equations.

## C-star tensor scope

Gerard J. Murphy, *C*-Algebras and Operator Theory*, Academic Press,
1990, §§6.3–6.4, gives spatial tensor representations and their norm,
the maximal norm and commuting universal property, and comparison with
arbitrary representations (Theorem 6.3.3, Corollary 6.3.6,
Theorem 6.3.7 and Theorem 6.4.4). The unitization comparisons in
6.4.9–6.4.10 retain nonunital coefficients.

Bruce Blackadar, *K-Theory for Operator Algebras*, second edition,
Cambridge University Press, 1998, MSRI Publications 5, §14.4
Definition 14.4.1 and its following paragraphs give the graded signs and
minimal/maximal graded completions. The displayed grading factor is the
realization of those signs. Paragraphs 5.1.1–5.1.2 identify the original
finite corners and compact stabilization. The zero tensor is the
zero-coefficient specialization; no separability or nuclearity premise is
added.

## Busby scope

Blackadar, second edition (1998), Definition 15.2.1 constructs the Busby
invariant from the ideal action. Definition 15.3.1 and
Example 15.3.2(a) give the closed pullback and natural reconstruction of
any short exact C-star extension. The first equivalence in §15.4 fixes
the ideal and quotient identifications.

The article exchanges the two product coordinates. Essentiality concerns
injectivity of the multiplier coordinate alone; it is not an assumption
on the printed pullback reconstruction. The zero ideal satisfies the
same reconstruction equations.

## Relative K0 scope

Blackadar, second edition (1998), 5.1.1–5.1.2 constructs the actual
finite-corner algebraic direct limit and $V(A)$, with orthogonal
addition. §5.2 gives functoriality and homotopy invariance.
Definition 5.3.1 gives group completion, Proposition 5.4.1 identifies
relative $K_0(A^+,A)$ with the scalar kernel, and Definition 5.5.1
and its following paragraph permit that kernel as the definition of
$K_0(A)$.

The discussion in 5.5.2–5.5.5 distinguishes this nonunital group from
the group completion of $V(A)$ alone. Neither cancellation nor a
projection/completion replacement of the defining quotient is assumed.

## Relative K1 scope

Blackadar, second edition (1998), §8.1 defines the relative
$\mathrm{GL}_n(A)$ subgroup and the finite-corner embeddings.
Definition 8.1.1 uses their stable identity-component quotient.
The following paragraph supplies polar deformation to the unitary
picture; Proposition 8.1.3 identifies multiplication with block sum,
and 8.1.5 supplies unitization functoriality.

The article's scalar-kernel presentation is a source-identification
deduction. At each finite stage the split scalar map factors an
invertible $u$ into $u\,s(\epsilon u)^{-1}$ in the relative subgroup
and its scalar matrix. The scalar invertible group is path connected,
consistent with Example 8.1.2(a). Passing to finite-stage components
gives the stated kernel without replacing stabilization by a fixed size.

## Graded interior tensor scope

Blackadar, second edition (1998), §13.5 Definition 13.5.1 gives the
balanced coefficient-valued form, its zero-norm quotient and completion
for a coefficient star representation; nondegeneracy is not required.
Paragraph 14.4.2 gives the sum grading. The creation-operator and adjoint
formulas appear at the beginning of §18.3.

The [completed interior tensor](../roadmap/Analysis/operator-algebras/hilbert-c-star-modules/interior-tensor-products-of-hilbert-c-modules/the-literal-completed-balanced-internal-tensor/completed-tensor.md),
its [C-star module structure](../roadmap/Analysis/operator-algebras/hilbert-c-star-modules/interior-tensor-products-of-hilbert-c-modules/the-literal-completed-balanced-internal-tensor/completed-cstar-module.md),
[pure-vector balance](../roadmap/Analysis/operator-algebras/hilbert-c-star-modules/interior-tensor-products-of-hilbert-c-modules/the-literal-completed-balanced-internal-tensor/completed-pure-balance.md)
and [dense span](../roadmap/Analysis/operator-algebras/hilbert-c-star-modules/interior-tensor-products-of-hilbert-c-modules/the-literal-completed-balanced-internal-tensor/completed-pure-dense-span.md)
are reused for this scope. The [completed grading](../roadmap/Analysis/operator-algebras/graded-c-star-algebras/graded-hilbert-c-modules/gradings-on-completed-internal-tensors/completed-grading.md)
and its [pure-vector formula](../roadmap/Analysis/operator-algebras/graded-c-star-algebras/graded-hilbert-c-modules/gradings-on-completed-internal-tensors/completed-grading-generator-pure.md),
and the [creation operator](../roadmap/Analysis/operator-algebras/hilbert-c-star-modules/operators-on-interior-tensor-products-and-change/creation/completed-creation.md)
with its [adjoint formula](../roadmap/Analysis/operator-algebras/hilbert-c-star-modules/operators-on-interior-tensor-products-and-change/creation/completed-creation-adjoint-pure.md),
retain the same nonunital and possibly degenerate coefficient representations.

For subsequent module constructions, full countability preservation for
the interior tensor product of two complete countably generated graded
right Hilbert modules is a separate source-identification target. The
coefficient algebras remain independent, graded and possibly nonunital;
the representation remains an arbitrary graded nonunital star
representation, possibly degenerate. The tensor has its original
Gram-completion norm. No separability, sigma-unitality, fullness, nonzero
or nondegeneracy assumption is added. A settling source for this full
separate target is still needed.

## Stabilization scope

Blackadar, second edition (1998), Theorem 13.6.2 states
$E\oplus H_B\cong H_B$ for a countably generated Hilbert $B$-module.
Its proof first reduces to the coefficient unitization and then
restricts to the original $B$-modules. It does not add
sigma-unitality of $B$. The graded degree-zero assertion is
Theorem 14.6.1.

The projection realization is the restriction of that unitary to the
$E$ summand. The compact generating-map construction is first made
over the forced unitization, and its restriction returns to $E$ and
$H_B$; it is not a compact dense-range map onto the original
$H_B$ for arbitrary non-sigma-unital coefficients.
