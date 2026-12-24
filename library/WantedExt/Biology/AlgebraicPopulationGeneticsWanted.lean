/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Algebraic population genetics: Bernstein populations and genetic algebras

Ten statements to prove from the algebraic theory of Mendelian inheritance, in two groups. The
exact hypotheses and conclusions are in the docstrings of the statements; each docstring names
the works it rests on, with their locators, and any clause that no source proves. An algebra
here is a real vector space with a bilinear product that need not be associative. A commutative
baric algebra is one whose product is commutative and which carries a weight: a linear form
$\omega$, not identically zero, with $\omega(xy) = \omega(x)\,\omega(y)$ for all $x$ and $y$.

1. **Bernstein populations.** A quadratic stochastic operator on the probability simplex of
   $\mathbb{R}^n$, with symmetric nonnegative heredity coefficients that sum to one, reaches
   equilibrium after one generation from every state exactly when its algebra satisfies the
   Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ on all of $\mathbb{R}^n$. For commutative
   baric algebras satisfying this identity, three further statements give the idempotents and,
   in finite dimension, the Peirce decomposition relative to an idempotent of weight one, whose
   two summands have dimensions that do not depend on the idempotent; Lyubich's characterization
   of regular Bernstein algebras; and six multiplication tables, one of which every
   three-dimensional such algebra has.
2. **Train and genetic algebras.** For finite-dimensional commutative baric algebras, special
   train algebras are genetic in Schafer's sense, and genetic algebras are train algebras. The
   commutative duplicate of a genetic algebra is genetic, whereas the duplicate of a special
   train algebra need not be special train. The gametic algebra of a diploid locus with Mendelian
   segregation and its duplicate, the zygotic algebra, are special train algebras, and so are the
   gametic algebras of two linked loci and of a $2m$-ploid locus with two alleles, with stated
   principal powers of the kernel of the weight.

## References

Read first-hand, at the locators given in the docstrings:

- M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.) 34
  (1997), 107–130.
- P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London Math.
  Soc. (2) 9 (1975), 613–623.
- Yu. I. Lyubich, *A new advance in the Bernstein problem in mathematical genetics*, Stony Brook
  IMS Preprint 1996/9, arXiv:math/9608212v1 (August 1996), an unrefereed preprint.
- A. Wörz-Busekros, *Bernstein algebras*, Arch. Math. (Basel) 48 (1987), 388–398.
- S. González and C. Martínez, *Idempotent elements in a Bernstein algebra*, J. London Math. Soc.
  (2) 42 (1990), 430–436.
- I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2) 6
  (1941), 222–230.
- I. M. H. Etherington, *Special train algebras*, Quart. J. Math. Oxford Ser. 12 (1941), 1–8.
- H. Gonshor, *Special train algebras arising in genetics*, Proc. Edinburgh Math. Soc. (2) 12
  (1960), 41–53.
- H. Gonshor, *Special train algebras arising in genetics II*, Proc. Edinburgh Math. Soc. (2) 14
  (1965), 333–338.

Not read, and credited only as the works above cite them, at the locators they give:

- S. N. Bernstein, *Principe de stationarité et généralisation de la loi de Mendel*, C. R. Acad.
  Sci. Paris 177 (1923), 581–584 (not read; unverified).
- I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258
  (not read; unverified).
- R. D. Schafer, *Structure of genetic algebras*, Amer. J. Math. 71 (1949), 121–135
  (not read; unverified).
- Yu. I. Lyubich, *Basic concepts and theorems of the evolutionary genetics of free populations*,
  Russian Math. Surveys 26 (1971), no. 5, 51–123 (not read; unverified).
- Yu. I. Lyubich, *Bernstein algebras*, Uspekhi Mat. Nauk 32 (1977), no. 6, 261–263, in Russian
  (not read; unverified).
- Yu. I. Lyubich, *Mathematical Structures in Population Genetics*, Biomathematics 22,
  Springer-Verlag, Berlin, 1992 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.AlgebraicPopulationGeneticsWanted

/-! ## Bernstein populations -/

/-- **Bernstein's stationarity principle as an algebraic identity, as a statement to prove.**

Let $n \ge 0$, and let $p_{ijk}$, for $i, j, k \in \{1, \dots, n\}$, be real numbers with
$p_{ijk} = p_{jik}$, $p_{ijk} \ge 0$ and $\sum_{k=1}^n p_{ijk} = 1$ for all $i, j, k$. For
$x, y \in \mathbb{R}^n$ define the product $x \circ y \in \mathbb{R}^n$ and the quadratic
stochastic operator $V$ by
$$(x \circ y)_k = \sum_{i=1}^n \sum_{j=1}^n p_{ijk}\, x_i\, y_j, \qquad V(x) = x \circ x,$$
and let $\omega(x) = \sum_{i=1}^n x_i$ be the weight of $x$. Let $\Delta$ be the probability
simplex, the set of $x \in \mathbb{R}^n$ with $x_i \ge 0$ for every $i$ and $\omega(x) = 1$; it
is empty when $n = 0$. Yu. I. Lyubich states the following four statements, here in the form to
prove.

1. $V$ maps $\Delta$ into itself: for $x \in \Delta$, every coordinate of $V(x)$ is nonnegative
   and $\omega(V(x)) = 1$.
2. The product is commutative: $x \circ y = y \circ x$ for all $x, y \in \mathbb{R}^n$.
3. The weight is multiplicative: $\omega(x \circ y) = \omega(x)\,\omega(y)$ for all
   $x, y \in \mathbb{R}^n$.
4. (Stationarity.) $V(V(x)) = V(x)$ for every $x \in \Delta$ if and only if
   $V(V(x)) = \omega(x)^2\, V(x)$ for every $x \in \mathbb{R}^n$, that is, if and only if the
   Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$, with $x^2 = x \circ x$, holds for every
   $x \in \mathbb{R}^n$.

Source: Yu. I. Lyubich, *A new advance in the Bernstein problem in mathematical genetics*, Stony
Brook IMS Preprint 1996/9, arXiv:math/9608212v1 (August 1996), an unrefereed preprint. Its
Section 1, displays (1.1) to (1.3), sets up the operator; its Section 2, display (2.1) and the
remark after it, gives the commutative product, and display (2.2) the invariance of the simplex
and the multiplicative weight (statements 1 to 3); its Section 2, Lemma 2.1, gives statement 4,
which Lyubich traces there to his *Basic concepts and theorems of the evolutionary genetics of
free populations*, Russian Math. Surveys 26 (1971), no. 5, 51–123 (not read; unverified).
P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London Math.
Soc. (2) 9 (1975), 613–623, Section 2, p. 614, and M. L. Reed, *Algebraic structure of genetic
inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130, Section 4, p. 118, give
statements 2 to 4 for the operator extended from the simplex to all vectors, and Reed's
Proposition 3.1, p. 112, proves statement 3 for any such coefficients. The stationarity
principle is due to S. N. Bernstein, *Principe de stationarité et généralisation de la loi de
Mendel*, C. R. Acad. Sci. Paris 177 (1923), 581–584 (not read; unverified), as cited in Holgate
(1975), reference 2, and in Reed (1997), reference [3]. -/
theorem_wanted bernstein_stationarity_iff_bernstein_identity {n : ℕ}
    (p : Fin n → Fin n → Fin n → ℝ) (hsymm : ∀ i j k, p i j k = p j i k)
    (hnonneg : ∀ i j k, 0 ≤ p i j k) (hsum : ∀ i j, ∑ k, p i j k = 1) :
    let heredityMul : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ := fun x y k =>
      ∑ i, ∑ j, p i j k * x i * y j
    let V : (Fin n → ℝ) → Fin n → ℝ := fun x => heredityMul x x
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∀ k, 0 ≤ V x k) ∧ ∑ k, V x k = 1) ∧
    (∀ x y : Fin n → ℝ, heredityMul x y = heredityMul y x) ∧
    (∀ x y : Fin n → ℝ, ∑ k, heredityMul x y k = (∑ i, x i) * ∑ j, y j) ∧
    ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → V (V x) = V x) ↔
      ∀ x : Fin n → ℝ, V (V x) = (∑ i, x i) ^ 2 • V x)

/-! ## Commutative baric algebras and Bernstein algebras -/

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- **Commutative baric algebra.** Let $A$ be a real vector space with a bilinear product
$(x, y) \mapsto xy$, not assumed associative, and let $\omega \colon A \to \mathbb{R}$ be a
linear form. Then $A$ is a commutative baric algebra with weight $\omega$ when the product is
commutative, $xy = yx$ for all $x, y \in A$, and the weight is multiplicative and not
identically zero: $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and
$\omega(x) \ne 0$ for some $x \in A$.

Source: M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.)
34 (1997), 107–130, Section 3.1, p. 112, defines a baric algebra over a field as an algebra with
a nonzero algebra homomorphism to the field, its weight function, and A. Wörz-Busekros,
*Bernstein algebras*, Arch. Math. (Basel) 48 (1987), 388–398, Section 1, display (1.1), p. 388,
gives the same definition for commutative algebras. The notion is due to I. M. H. Etherington,
*Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258, Section 3 (not read;
unverified), as cited in P. Holgate, *Genetic algebras satisfying Bernstein's stationarity
principle*, J. London Math. Soc. (2) 9 (1975), 613–623, p. 614, and in I. M. H. Etherington,
*Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2) 6 (1941), 222–230, Section 4(b),
p. 229. Taking the real numbers as the field is this file's convention. -/
structure IsCommBaric (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop where
  /-- **Commutativity.** The product is commutative: $xy = yx$ for all $x, y \in A$.

  Source: A. Wörz-Busekros, *Bernstein algebras*, Arch. Math. (Basel) 48 (1987), 388–398,
  Section 1, p. 388, defines baric algebras among commutative algebras, and M. L. Reed,
  *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997),
  107–130, Definition 3.3, p. 116, and Definition 4.1, pp. 118–119, start from a commutative
  baric algebra. -/
  comm : ∀ x y, mul x y = mul y x
  /-- **Multiplicative weight.** The weight is multiplicative:
  $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$.

  Source: the homomorphism condition in the definition of a baric algebra in M. L. Reed,
  *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997),
  107–130, Section 3.1, p. 112, and in A. Wörz-Busekros, *Bernstein algebras*, Arch. Math.
  (Basel) 48 (1987), 388–398, Section 1, display (1.1), p. 388. -/
  map_mul : ∀ x y, ω (mul x y) = ω x * ω y
  /-- **Nonzero weight.** The weight is not identically zero: $\omega(x) \ne 0$ for some
  $x \in A$.

  Source: the nontriviality of the homomorphism in the definition of a baric algebra in
  M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.) 34
  (1997), 107–130, Section 3.1, p. 112, and in A. Wörz-Busekros, *Bernstein algebras*, Arch.
  Math. (Basel) 48 (1987), 388–398, Section 1, display (1.1), p. 388. -/
  ne_zero : ω ≠ 0

/-- **Peirce decomposition and type of a Bernstein algebra, as a statement to prove.**

Let $A$ be a finite-dimensional real vector space with a bilinear product $(x, y) \mapsto xy$
and a linear form $\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra:
$xy = yx$ and $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not
identically zero. Assume the Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ for every
$x \in A$, where $x^2 = xx$. Let $N = \ker \omega$, and for $e \in A$ define the Peirce
subspaces
$$U_e = \{u \in N : eu = \tfrac12 u\}, \qquad Z_e = \{z \in N : ez = 0\}.$$
The works cited below state the following three statements, except the uniqueness of $u$ in
statement 2, which the sources do not prove; here they are in the form to prove.

1. (Idempotents.) An element $e \in A$ satisfies $e \ne 0$ and $e^2 = e$ if and only if
   $e = x^2$ for some $x \in A$ with $\omega(x) = 1$.
2. (Peirce decomposition.) For every $e \in A$ with $\omega(e) = 1$ and $e^2 = e$:
   - $U_e + Z_e = N$ and $U_e \cap Z_e = 0$;
   - $uu' \in Z_e$ for all $u, u' \in U_e$; $uz \in U_e$ for all $u \in U_e$ and $z \in Z_e$;
     and $zz' \in U_e$ for all $z, z' \in Z_e$;
   - an element $f \in A$ satisfies $\omega(f) = 1$ and $f^2 = f$ if and only if there is
     exactly one $u \in U_e$ with $f = e + u + u^2$.
3. (Invariance of dimensions.) For all $e, f \in A$ with $\omega(e) = \omega(f) = 1$, $e^2 = e$
   and $f^2 = f$, one has $\dim U_e = \dim U_f$ and $\dim Z_e = \dim Z_f$.

Source: A. Wörz-Busekros, *Bernstein algebras*, Arch. Math. (Basel) 48 (1987), 388–398,
Section 1, p. 389, attributing these facts to Lyubich and to Holgate: the existence of an
idempotent, the decomposition (1.3) to (1.6), the products (1.7) and (1.15) and the set of
idempotents (1.17); and p. 390, the invariance of $\dim U$ and the type of the algebra.
S. González and C. Martínez, *Idempotent elements in a Bernstein algebra*, J. London Math. Soc.
(2) 42 (1990), 430–436, p. 431, Observations 1 to 3 and the inclusions listed after them, which
describe $U_e$ both as $eN$ and by $ex = \tfrac12 x$, and p. 432 for the set of idempotents.
P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London Math.
Soc. (2) 9 (1975), 613–623, p. 614 for squares of elements of weight one, and Theorem 2, p. 617,
for the idempotents. Statement 1 in both directions, and the invariance of both dimensions, are
also in Yu. I. Lyubich, *A new advance in the Bernstein problem in mathematical genetics*, Stony
Brook IMS Preprint 1996/9, arXiv:math/9608212v1 (August 1996), an unrefereed preprint,
Section 2, after display (2.4) and after display (2.5). -/
theorem_wanted bernstein_algebra_peirce_decomposition [FiniteDimensional ℝ A]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) :
    let U : A → Submodule ℝ A := fun e =>
      LinearMap.ker ω ⊓ LinearMap.ker (mul e - (1 / 2 : ℝ) • (LinearMap.id : A →ₗ[ℝ] A))
    let Z : A → Submodule ℝ A := fun e => LinearMap.ker ω ⊓ LinearMap.ker (mul e)
    (∀ e : A, (e ≠ 0 ∧ mul e e = e) ↔ ∃ x, ω x = 1 ∧ e = mul x x) ∧
    (∀ e : A, ω e = 1 → mul e e = e →
      U e ⊔ Z e = LinearMap.ker ω ∧
      U e ⊓ Z e = ⊥ ∧
      (∀ u ∈ U e, ∀ u' ∈ U e, mul u u' ∈ Z e) ∧
      (∀ u ∈ U e, ∀ z ∈ Z e, mul u z ∈ U e) ∧
      (∀ z ∈ Z e, ∀ z' ∈ Z e, mul z z' ∈ U e) ∧
      ∀ f : A, (ω f = 1 ∧ mul f f = f) ↔ ∃! u : A, u ∈ U e ∧ f = e + u + mul u u) ∧
    ∀ e f : A, ω e = 1 → mul e e = e → ω f = 1 → mul f f = f →
      Module.finrank ℝ (U e) = Module.finrank ℝ (U f) ∧
      Module.finrank ℝ (Z e) = Module.finrank ℝ (Z f)

/-- **Regular Bernstein algebra in Lyubich's sense.** Let $A$ be a real vector space with a
bilinear product $(x, y) \mapsto xy$ and a linear form $\omega \colon A \to \mathbb{R}$. A linear
form $\ell \colon A \to \mathbb{R}$ is invariant when $\ell(a^2) = \omega(a)\,\ell(a)$ for every
$a \in A$, where $a^2 = aa$. The algebra is regular when squares depend only on the values of the
invariant linear forms: $x^2 = y^2$ for all $x, y \in A$ such that $\ell(x) = \ell(y)$ for every
invariant linear form $\ell$.

Source: Yu. I. Lyubich, *A new advance in the Bernstein problem in mathematical genetics*, Stony
Brook IMS Preprint 1996/9, arXiv:math/9608212v1 (August 1996), an unrefereed preprint, Section 2,
displays (2.26) and (2.27) and the sentence before them: a linear form is invariant when it
satisfies (2.27), and a baric algebra is regular when the product $xy$ depends only on the values
of the invariant forms at $x$ and at $y$. Its Section 1, displays (1.7) and (1.8), gives the same
notions for quadratic operators and credits them to Lyubich's *Basic concepts and theorems of
the evolutionary genetics of free populations*, Russian Math. Surveys 26 (1971), no. 5, 51–123,
and to his *Mathematical Structures in Population Genetics*, Biomathematics 22,
Springer-Verlag, Berlin, 1992, Section 4.1 (both not read; unverified). The invariance condition
above is (2.27) with its two arguments equal; asking regularity of squares rather than of
products is this file's formulation. -/
def IsRegularBernstein (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y : A, (∀ ℓ : A →ₗ[ℝ] ℝ, (∀ a, ℓ (mul a a) = ω a * ℓ a) → ℓ x = ℓ y) →
    mul x x = mul y y

/-- **Lyubich's characterization of regular Bernstein algebras, as a statement to prove.**

Let $A$ be a real vector space with a bilinear product $(x, y) \mapsto xy$ and a linear form
$\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra: $xy = yx$ and
$\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not identically zero.
Assume the Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ for every $x \in A$, where
$x^2 = xx$. Let $N = \ker \omega$, and for $e \in A$ let $U_e = \{u \in N : eu = \tfrac12 u\}$
and $Z_e = \{z \in N : ez = 0\}$. Call a linear form $\ell \colon A \to \mathbb{R}$ invariant
when $\ell(a^2) = \omega(a)\,\ell(a)$ for every $a \in A$, and call $A$ regular when $x^2 = y^2$
for all $x, y \in A$ such that $\ell(x) = \ell(y)$ for every invariant linear form $\ell$.
Yu. I. Lyubich states statements 2 to 4 below; the sources do not prove statement 1. Here the
four statements are in the form to prove.

1. (Invariant forms.) For every $e \in A$ with $\omega(e) = 1$ and $e^2 = e$, a linear form
   $\ell$ is invariant if and only if $\ell$ vanishes on $Z_e$ and $\ell(nm) = 0$ for all
   $n, m \in N$.
2. (Criterion at every idempotent.) $A$ is regular if and only if, for every $e \in A$ with
   $\omega(e) = 1$ and $e^2 = e$, one has $uz = 0$ for all $u \in U_e$ and $z \in Z_e$, and
   $zz' = 0$ for all $z, z' \in Z_e$.
3. (Criterion at one idempotent.) $A$ is regular if and only if there is an $e \in A$ with
   $\omega(e) = 1$ and $e^2 = e$ such that $az = 0$ for all $a \in A$ and $z \in Z_e$.
4. (Annihilating subspace.) $A$ is regular if and only if there is a linear subspace
   $K \subseteq N$ with $ak = 0$ for all $a \in A$ and $k \in K$ such that
   $xy - \tfrac12 \bigl(\omega(y)\, x + \omega(x)\, y\bigr) \in K$ for all $x, y \in A$.

Source: Yu. I. Lyubich, *A new advance in the Bernstein problem in mathematical genetics*, Stony
Brook IMS Preprint 1996/9, arXiv:math/9608212v1 (August 1996), an unrefereed preprint,
Section 2. For statements 2 and 3, Theorem 2.7, by which regularity is equivalent to
$U W = 0$ and $W^2 = 0$ for the decomposition (2.5) of the kernel at a nonzero idempotent,
$U$ and $W$ being the subspaces called $U_e$ and $Z_e$ above; Lyubich credits it there to his
*Basic concepts and theorems of the evolutionary genetics of free populations*, Russian Math.
Surveys 26 (1971), no. 5, 51–123, and to Theorems 3.3.4, 3.4.15 and 3.4.17 of his *Mathematical
Structures in Population Genetics*, Biomathematics 22, Springer-Verlag, Berlin, 1992 (both not
read; unverified). For statement 4, the identity (2.29), $x^2 y = \omega(x)\, xy$, which
characterizes regularity and which he rewrites after Corollary 2.9 as the vanishing of every
product $R(x, z)\, y$, where $R(x, z) = 2xz - \omega(z)\, x - \omega(x)\, z$; he credits (2.29)
to his *Bernstein algebras*, Uspekhi Mat. Nauk 32 (1977), no. 6, 261–263, and to Theorem 3.3.6
of the book (both not read; unverified). -/
theorem_wanted isRegularBernstein_characterization
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) :
    let U : A → Submodule ℝ A := fun e =>
      LinearMap.ker ω ⊓ LinearMap.ker (mul e - (1 / 2 : ℝ) • (LinearMap.id : A →ₗ[ℝ] A))
    let Z : A → Submodule ℝ A := fun e => LinearMap.ker ω ⊓ LinearMap.ker (mul e)
    (∀ e : A, ω e = 1 → mul e e = e → ∀ ℓ : A →ₗ[ℝ] ℝ,
      (∀ a, ℓ (mul a a) = ω a * ℓ a) ↔
        (∀ z ∈ Z e, ℓ z = 0) ∧
          ∀ n ∈ LinearMap.ker ω, ∀ m ∈ LinearMap.ker ω, ℓ (mul n m) = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∀ e : A, ω e = 1 → mul e e = e →
        (∀ u ∈ U e, ∀ z ∈ Z e, mul u z = 0) ∧
          ∀ z ∈ Z e, ∀ z' ∈ Z e, mul z z' = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∃ e : A, ω e = 1 ∧ mul e e = e ∧ ∀ a : A, ∀ z ∈ Z e, mul a z = 0) ∧
    (IsRegularBernstein mul ω ↔
      ∃ K : Submodule ℝ A, K ≤ LinearMap.ker ω ∧ (∀ a : A, ∀ k ∈ K, mul a k = 0) ∧
        ∀ x y : A, mul x y - (1 / 2 : ℝ) • (ω y • x + ω x • y) ∈ K)

/-- **Classification of three-dimensional Bernstein algebras, as a statement to prove.**

P. Holgate sorts the three-dimensional Bernstein algebras over the complex numbers into four
types, by the dimensions of the subspaces of his Section 2, and gives a multiplication table for
each type, two of them with free parameters. The statement to prove here is a form of that
classification over the real numbers in which the parameters are normalized into six tables;
the source does not prove it in this form.

Let $A$ be a real vector space of dimension $3$ with a bilinear product $(x, y) \mapsto xy$ and
a linear form $\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra: $xy = yx$
and $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not identically
zero. Assume the Bernstein identity $(x^2)^2 = \omega(x)^2\, x^2$ for every $x \in A$, where
$x^2 = xx$. Then there are linearly independent $e, u, z \in A$ with $\omega(e) = 1$,
$\omega(u) = \omega(z) = 0$ and $e^2 = e$ whose remaining products, the others following by
commutativity, are given by one of the following six tables.

1. $eu = \tfrac12 u$, $ez = \tfrac12 z$, $u^2 = 0$, $uz = 0$, $z^2 = 0$.
2. $eu = 0$, $ez = 0$, $u^2 = 0$, $uz = 0$, $z^2 = 0$.
3. $eu = \tfrac12 u$, $ez = 0$, $u^2 = z$, $uz = 0$, $z^2 = 0$.
4. $eu = \tfrac12 u$, $ez = 0$, $u^2 = 0$, $uz = 0$, $z^2 = 0$.
5. $eu = \tfrac12 u$, $ez = 0$, $u^2 = 0$, $uz = 0$, $z^2 = u$.
6. $eu = \tfrac12 u$, $ez = 0$, $u^2 = 0$, $uz = u$, $z^2 = 0$.

Source: P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London
Math. Soc. (2) 9 (1975), 613–623, Section 4, p. 622, for the four types and their tables. His
Definition 1, p. 614, takes Bernstein algebras over the complex numbers, as M. L. Reed,
*Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130,
Section 4, p. 119, also notes. -/
theorem_wanted bernstein_algebra_three_dimensional_classification
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (hB : ∀ x, mul (mul x x) (mul x x) = ω x ^ 2 • mul x x) (h3 : Module.finrank ℝ A = 3) :
    ∃ e u z : A, LinearIndependent ℝ ![e, u, z] ∧ ω e = 1 ∧ ω u = 0 ∧ ω z = 0 ∧
      mul e e = e ∧
      ((mul e u = (1 / 2 : ℝ) • u ∧ mul e z = (1 / 2 : ℝ) • z ∧
          mul u u = 0 ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = 0 ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = z ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = 0 ∧ mul z z = 0) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = 0 ∧ mul z z = u) ∨
        (mul e u = (1 / 2 : ℝ) • u ∧ mul e z = 0 ∧ mul u u = 0 ∧ mul u z = u ∧ mul z z = 0))

/-! ## Train, special train and genetic algebras -/

/-- **Train algebra.** Let $A$ be a real vector space with a bilinear product
$(x, y) \mapsto xy$, not assumed associative, and a linear form $\omega \colon A \to \mathbb{R}$.
The principal powers of $x \in A$ are $x^1 = x$ and $x^{k+1} = x^k x$ for $k \ge 1$. The train
condition asks for an integer $r \ge 0$ and real numbers $\gamma_0, \dots, \gamma_{r-1}$ such
that every $x \in A$ satisfies
$$x^{r+1} + \sum_{i=0}^{r-1} \gamma_i\, \omega(x)^{r-i}\, x^{i+1} = 0,$$
an equation whose coefficients depend on $x$ only through $\omega(x)$; for $r = 0$ the sum is
empty.

Source: M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.)
34 (1997), 107–130, Section 3.4, p. 115: a finite-dimensional commutative algebra has a rank
polynomial, the monic polynomial in principal powers of least degree that annihilates every
element, with coefficients that are homogeneous polynomials in the coordinates; Definition 3.1,
p. 115, calls a baric algebra a train algebra when these coefficients are functions of the
weight, and the proof of Proposition 3.4, p. 115, writes them as constant multiples of powers
of the weight, which gives an equation of the form above. The notion is due to
I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258,
Section 4 (not read; unverified), as cited in P. Holgate, *Genetic algebras satisfying
Bernstein's stationarity principle*, J. London Math. Soc. (2) 9 (1975), 613–623, p. 613, and in
Reed (1997), Section 4, p. 118. Asking for some equation of this form, for any real vector space
with any product, rather than a condition on the rank polynomial of a finite-dimensional
commutative algebra, is this file's formulation. -/
def IsTrain (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∃ (r : ℕ) (γ : ℕ → ℝ), ∀ x : A,
    let xPow : ℕ → A := fun k => (fun y : A => mul y x)^[k] x
    xPow r + ∑ i ∈ Finset.range r, (γ i * ω x ^ (r - i)) • xPow i = 0

/-- **Special train algebra.** Let $A$ be a real vector space with a bilinear product
$(x, y) \mapsto xy$ and a linear form $\omega \colon A \to \mathbb{R}$, and let
$N = \ker \omega$. The principal powers of $N$ are the linear subspaces $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{ab : a \in N^k, \ b \in N\}$ for $k \ge 1$. The special train
condition asks that $N^{m+1} = 0$ for some integer $m \ge 0$, and that every principal power be
closed under multiplication on the left by $A$: $aw \in N^{k+1}$ for every integer $k \ge 0$,
every $a \in A$ and every $w \in N^{k+1}$.

Source: M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.)
34 (1997), 107–130, Definition 3.2, p. 116: a baric algebra whose weight kernel $N$ is
nilpotent and whose principal powers, $N_1 = N$ and $N_i = N_{i-1} N$, are all ideals; Reed
credits the notion to Etherington on the same page. H. Gonshor, *Special train algebras arising
in genetics*, Proc. Edinburgh Math. Soc. (2) 12 (1960), 41–53, Section 2, p. 41, uses the same
powers of the ideal of elements of weight zero. The notion is from I. M. H. Etherington,
*Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258, p. 246 (not read;
unverified), as cited in I. M. H. Etherington, *Special train algebras*, Quart. J. Math. Oxford
Ser. 12 (1941), 1–8, Section 3, p. 2, which lists the three postulates of the definition, and in
I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2) 6 (1941),
222–230, Section 4(b), p. 230. Writing nilpotence as the vanishing of a principal power, asking
closure under multiplication on the left, which is the ideal property for a commutative
product, and leaving the baric condition to the statements that use this predicate, is this
file's formulation. -/
def IsSpecialTrain (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  let NPow : ℕ → Submodule ℝ A := fun k =>
    (fun P : Submodule ℝ A => Submodule.map₂ mul P (LinearMap.ker ω))^[k] (LinearMap.ker ω)
  (∃ m : ℕ, NPow m = ⊥) ∧ ∀ k : ℕ, ∀ a : A, ∀ x ∈ NPow k, mul a x ∈ NPow k

/-- **Genetic algebra in Schafer's sense.** Let $A$ be a finite-dimensional real vector space
with a bilinear product $(x, y) \mapsto xy$ and a linear form $\omega \colon A \to \mathbb{R}$,
and for $a \in A$ let $L_a \colon A \to A$ be the multiplication operator $L_a(b) = ab$. The
genetic condition asks that for every integer $k \ge 0$, all
$x_1, \dots, x_k, y_1, \dots, y_k \in A$ with $\omega(x_i) = \omega(y_i)$ for every $i$, and
every polynomial $f$ in $k$ noncommuting variables with real coefficients, the linear operators
$f(L_{x_1}, \dots, L_{x_k})$ and $f(L_{y_1}, \dots, L_{y_k})$ on $A$ have the same
characteristic polynomial.

Source: M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.)
34 (1997), 107–130, Section 3.5, p. 116: the transformation algebra of a commutative algebra
consists of the polynomials in its multiplication operators together with the identity, and
Definition 3.3, p. 116, attributed there to Schafer, calls a commutative baric algebra genetic
when the characteristic polynomial of each element of the transformation algebra built from the
multiplication operators of $x_1, \dots, x_s$ is a function of the weights of
$x_1, \dots, x_s$. The notion is due to R. D. Schafer, *Structure of genetic algebras*, Amer. J.
Math. 71 (1949), 121–135 (not read; unverified), as cited in Reed (1997), reference [32], and in
P. Holgate, *Genetic algebras satisfying Bernstein's stationarity principle*, J. London Math.
Soc. (2) 9 (1975), 613–623, p. 613. Writing dependence on the weights as equality of
characteristic polynomials whenever the weights agree, and leaving the commutative baric
condition to the statements that use this predicate, is this file's formulation. -/
def IsGenetic [FiniteDimensional ℝ A] (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) : Prop :=
  ∀ (k : ℕ) (x y : Fin k → A), (∀ i, ω (x i) = ω (y i)) → ∀ f : FreeAlgebra ℝ (Fin k),
    LinearMap.charpoly (FreeAlgebra.lift ℝ (fun i => (mul (x i) : Module.End ℝ A)) f) =
      LinearMap.charpoly (FreeAlgebra.lift ℝ (fun i => (mul (y i) : Module.End ℝ A)) f)

/-- **Commutative duplicate.** Let $A$ and $D$ be real vector spaces, let $A$ carry a bilinear
product $(a, b) \mapsto ab$ and $D$ a bilinear product $(s, t) \mapsto s \cdot t$, and let
$(a, b) \mapsto a \circ b$ be a bilinear map from $A \times A$ to $D$. Write $\dim$ for the
dimension of a real vector space, taken to be $0$ for an infinite-dimensional one. The map
$\circ$ exhibits $D$ as the commutative duplicate of $A$ when the following four conditions
hold.

1. $a \circ b = b \circ a$ for all $a, b \in A$.
2. The elements $a \circ b$ with $a, b \in A$ span $D$.
3. $2 \dim D = \dim A \,(\dim A + 1)$.
4. $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all $a, b, c, d \in A$.

Source: I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2) 6
(1941), 222–230, Section 1, pp. 222–223: for an algebra with basis $a_1, \dots, a_n$, the
duplicate has as basis the formal products $a_\mu a_\nu$, and two of them are multiplied by
forming both products in the algebra and keeping the result as a quadratic form, which is
condition 4; for a commutative algebra $a_\mu a_\nu = a_\nu a_\mu$, and the duplicate is a
commutative algebra of dimension $n(n+1)/2$, which gives conditions 1 to 3; Section 2, p. 224,
matches the elements of the duplicate with quadratic forms in the algebra. On p. 222
Etherington says that the process was first defined in his *Genetic algebras*, Proc. Roy. Soc.
Edinburgh 59 (1939), 242–258 (not read; unverified). M. L. Reed, *Algebraic structure of genetic
inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130, Section 2, p. 111, realizes the
commutative duplicate as the quotient of $A \otimes A$ by the span of the elements
$x \otimes y - y \otimes x$, with the product $(a, b)(c, d) = (ab, cd)$, and credits that
basis-free form to Gonshor.
Describing the duplicate by conditions 1 to 3, in place of that quotient, and taking the
dimension of an infinite-dimensional space to be $0$, is this file's formulation. -/
structure IsCommDuplicate {D : Type*} [AddCommGroup D] [Module ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) :
    Prop where
  /-- **Symmetry.** The bilinear map is symmetric: $a \circ b = b \circ a$ for all
  $a, b \in A$.

  Source: I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2)
  6 (1941), 222–230, Section 1, p. 223, where the commutative duplicate does not distinguish
  $a_\mu a_\nu$ from $a_\nu a_\mu$; M. L. Reed, *Algebraic structure of genetic inheritance*,
  Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130, Section 2, p. 111, where the duplicate is
  the quotient of $A \otimes A$ by the span of the $x \otimes y - y \otimes x$. -/
  symm : ∀ a b, dup a b = dup b a
  /-- **Spanning.** The elements $a \circ b$ with $a, b \in A$ span $D$.

  Source: I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2)
  6 (1941), 222–230, Section 1, p. 223, where the products $a_\mu a_\nu$ of basis elements form
  a basis of the duplicate; M. L. Reed, *Algebraic structure of genetic inheritance*, Bull.
  Amer. Math. Soc. (N.S.) 34 (1997), 107–130, Section 2, p. 111, where the duplicate is a
  quotient of $A \otimes A$. -/
  span_eq_top : Submodule.map₂ dup ⊤ ⊤ = ⊤
  /-- **Dimension of the duplicate.** $2 \dim D = \dim A \,(\dim A + 1)$, where the dimension of
  an infinite-dimensional real vector space is taken to be $0$.

  Source: I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2)
  6 (1941), 222–230, Section 1, p. 223, where the commutative duplicate of an algebra of
  dimension $n$ has dimension $n(n+1)/2$. Taking the dimension of an infinite-dimensional space
  to be $0$ is this file's convention. -/
  finrank_eq : 2 * Module.finrank ℝ D = Module.finrank ℝ A * (Module.finrank ℝ A + 1)
  /-- **Duplicate product.** $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all
  $a, b, c, d \in A$.

  Source: I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2)
  6 (1941), 222–230, Section 1, displays (1.5) to (1.7), p. 223; M. L. Reed, *Algebraic
  structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130,
  Section 2, p. 111, where the product is $(a, b)(c, d) = (ab, cd)$. -/
  mul_apply : ∀ a b c d, mulD (dup a b) (dup c d) = dup (mul a b) (mul c d)

/-- **Special train algebras are genetic, and genetic algebras are train algebras, as a
statement to prove.**

M. L. Reed reports two results of Schafer: special train algebras are genetic, and genetic
algebras are train algebras, the latter obtained by applying the genetic condition to one
multiplication operator. Here the result is in the form to prove.

Let $A$ be a finite-dimensional real vector space with a bilinear product $(x, y) \mapsto xy$
and a linear form $\omega \colon A \to \mathbb{R}$ making $A$ a commutative baric algebra:
$xy = yx$ and $\omega(xy) = \omega(x)\,\omega(y)$ for all $x, y \in A$, and $\omega$ is not
identically zero. Consider the following three conditions on $A$.

- (Special train.) With $N = \ker \omega$, $N^1 = N$ and
  $N^{k+1} = \operatorname{span}\{ab : a \in N^k, \ b \in N\}$ for $k \ge 1$: $N^{m+1} = 0$ for
  some integer $m \ge 0$, and $aw \in N^{k+1}$ for every integer $k \ge 0$, every $a \in A$ and
  every $w \in N^{k+1}$.
- (Genetic.) With $L_a(b) = ab$: for every integer $k \ge 0$, all
  $x_1, \dots, x_k, y_1, \dots, y_k \in A$ with $\omega(x_i) = \omega(y_i)$ for every $i$, and
  every polynomial $f$ in $k$ noncommuting variables with real coefficients, the operators
  $f(L_{x_1}, \dots, L_{x_k})$ and $f(L_{y_1}, \dots, L_{y_k})$ on $A$ have the same
  characteristic polynomial.
- (Train.) With the principal powers $x^1 = x$ and $x^{k+1} = x^k x$: there are an integer
  $r \ge 0$ and real numbers $\gamma_0, \dots, \gamma_{r-1}$ such that
  $x^{r+1} + \sum_{i=0}^{r-1} \gamma_i\, \omega(x)^{r-i}\, x^{i+1} = 0$ for every $x \in A$.

Then the special train condition implies the genetic condition, and the genetic condition
implies the train condition.

Source: M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math. Soc. (N.S.)
34 (1997), 107–130, Section 3.5, p. 116, for both implications, which Reed attributes to
R. D. Schafer, *Structure of genetic algebras*, Amer. J. Math. 71 (1949), 121–135 (not read;
unverified), and Definitions 3.1 to 3.3, pp. 115–116, for the three notions. I. M. H.
Etherington, *Special train algebras*, Quart. J. Math. Oxford Ser. 12 (1941), 1–8, Section 4,
p. 5, proves that a commutative special train algebra is a train algebra. The train condition
here asks only for some equation of the stated form; Reed's rank equation of a train algebra
has that form, as the proof of his Proposition 3.4, p. 115, shows. -/
theorem_wanted isGenetic_of_isSpecialTrain_and_isTrain_of_isGenetic [FiniteDimensional ℝ A]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω) :
    (IsSpecialTrain mul ω → IsGenetic mul ω) ∧ (IsGenetic mul ω → IsTrain mul ω)

/-- **Duplication preserves genetic algebras, as a statement to prove.**

I. M. H. Etherington states that the duplicate of a baric algebra is baric, each element having
the weight of its image in the algebra, and M. L. Reed states that Schafer proved genetic
algebras closed under commutative duplication. Here the result is in the form to prove.

Let $A$ and $D$ be finite-dimensional real vector spaces. Let $A$ carry a bilinear product
$(a, b) \mapsto ab$ and a linear form $\omega$ making $A$ a commutative baric algebra: $ab = ba$
and $\omega(ab) = \omega(a)\,\omega(b)$ for all $a, b \in A$, and $\omega$ is not identically
zero. Let $D$ carry a bilinear product $(s, t) \mapsto s \cdot t$, and let
$(a, b) \mapsto a \circ b$ be a bilinear map from $A \times A$ to $D$ exhibiting $D$ as the
commutative duplicate of $A$: $a \circ b = b \circ a$ for all $a, b$; the elements $a \circ b$
span $D$; $2 \dim D = \dim A \,(\dim A + 1)$; and
$(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all $a, b, c, d$. Let $\omega_D$ be a
linear form on $D$ with $\omega_D(a \circ b) = \omega(a)\,\omega(b)$ for all $a, b \in A$. Call
an algebra $B$ with a linear form $\beta$ and multiplication operators $L_b(c) = bc$ genetic
when, for every integer $k \ge 0$, all $x_1, \dots, x_k, y_1, \dots, y_k \in B$ with
$\beta(x_i) = \beta(y_i)$ for every $i$, and every polynomial $f$ in $k$ noncommuting variables
with real coefficients, the operators $f(L_{x_1}, \dots, L_{x_k})$ and
$f(L_{y_1}, \dots, L_{y_k})$ on $B$ have the same characteristic polynomial. Then:

1. $D$, with the product $\cdot$, is a commutative baric algebra with weight $\omega_D$;
2. if $A$ with $\omega$ is genetic, then $D$ with $\omega_D$ is genetic.

Source: I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2) 6
(1941), 222–230, Theorem VII, p. 229, for statement 1, and Section 1, p. 223, for the
commutativity of the duplicate of a commutative algebra. M. L. Reed, *Algebraic structure of
genetic inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130, Section 3.5, p. 116,
for statement 2, which Reed attributes to R. D. Schafer, *Structure of genetic algebras*, Amer.
J. Math. 71 (1949), 121–135 (not read; unverified). -/
theorem_wanted isCommBaric_and_isGenetic_of_isCommDuplicate [FiniteDimensional ℝ A]
    {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hA : IsCommBaric mul ω)
    (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) (hdup : IsCommDuplicate mul mulD dup)
    (ωD : D →ₗ[ℝ] ℝ) (hωD : ∀ a b, ωD (dup a b) = ω a * ω b) :
    IsCommBaric mulD ωD ∧ (IsGenetic mul ω → IsGenetic mulD ωD)

/-- **Duplication does not preserve special train algebras, as a statement to prove.**

I. M. H. Etherington states that duplicating a special train algebra yields a train algebra
that can fail to be special train, and that zygotic algebras, the duplicates of gametic
algebras, can fail in the same way; M. L. Reed reports this observation of Etherington for
zygotic algebras. Here the result is in the form to prove.

Call an algebra $B$, a real vector space with a bilinear product $(b, c) \mapsto bc$, special
train for a linear form $\beta$ on $B$ when, with $N = \ker \beta$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{bc : b \in N^k, \ c \in N\}$ for $k \ge 1$, one has
$N^{m+1} = 0$ for some integer $m \ge 0$ and $bw \in N^{k+1}$ for every integer $k \ge 0$, every
$b \in B$ and every $w \in N^{k+1}$. Write $\dim$ for the dimension of a real vector space, taken
to be $0$ for an infinite-dimensional one. The following assertion is false. For all real vector
spaces $G$ and $Z$ with $G$ finite-dimensional, every bilinear product $(a, b) \mapsto ab$ and
linear form $\omega$ on $G$, every bilinear product $(s, t) \mapsto s \cdot t$ and linear form
$\omega_Z$ on $Z$, and every bilinear map $(a, b) \mapsto a \circ b$ from $G \times G$ to $Z$,
if the following four conditions hold, then $Z$ with the product $\cdot$ is special train for
$\omega_Z$:

1. $G$ is a commutative baric algebra with weight $\omega$: $ab = ba$ and
   $\omega(ab) = \omega(a)\,\omega(b)$ for all $a, b \in G$, and $\omega$ is not identically
   zero;
2. $G$ is special train for $\omega$;
3. $\circ$ exhibits $Z$ as the commutative duplicate of $G$: $a \circ b = b \circ a$ for all
   $a, b$; the elements $a \circ b$ span $Z$; $2 \dim Z = \dim G \,(\dim G + 1)$; and
   $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all $a, b, c, d \in G$;
4. $\omega_Z(a \circ b) = \omega(a)\,\omega(b)$ for all $a, b \in G$.

Source: I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2) 6
(1941), 222–230, Section 4(b), p. 230, for duplicates of special train algebras, and
I. M. H. Etherington, *Special train algebras*, Quart. J. Math. Oxford Ser. 12 (1941), 1–8,
Section 5, footnote on p. 6, for zygotic algebras. M. L. Reed, *Algebraic structure of genetic
inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130, Section 3.4, p. 116. -/
theorem_wanted not_isSpecialTrain_of_isCommDuplicate :
    ¬ ∀ (G Z : Type) [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
      [AddCommGroup Z] [Module ℝ Z] (mul : G →ₗ[ℝ] G →ₗ[ℝ] G) (ω : G →ₗ[ℝ] ℝ)
      (mulD : Z →ₗ[ℝ] Z →ₗ[ℝ] Z) (dup : G →ₗ[ℝ] G →ₗ[ℝ] Z) (ωD : Z →ₗ[ℝ] ℝ),
      IsCommBaric mul ω → IsSpecialTrain mul ω → IsCommDuplicate mul mulD dup →
        (∀ a b, ωD (dup a b) = ω a * ω b) → IsSpecialTrain mulD ωD

/-- **The gametic and zygotic algebras of a diploid locus are special train algebras, as a
statement to prove.**

H. Gonshor states that the gametic algebra of one locus with finitely many alleles, in which the
product of two alleles is half their sum, is a special train algebra whose ideal of elements of
weight zero has zero square, and that its zygotic algebra, obtained by duplication, is a special
train algebra. Here the result is in the form to prove; the sources do not prove statement 3
beyond the Bernstein identity for two alleles, nor statements 1 and 2 for an
infinite-dimensional $A$.

Let $A$ be a real vector space with a linear form $\omega$ that is not identically zero, and give
$A$ the product of the gametic algebra of a diploid autosomal locus with Mendelian segregation,
$$xy = \tfrac12 \bigl(\omega(y)\, x + \omega(x)\, y\bigr).$$
Let $D$, the zygotic algebra, be a real vector space with a bilinear product
$(s, t) \mapsto s \cdot t$ and a linear form $\omega_D$, and let $(a, b) \mapsto a \circ b$ be a
bilinear map from $A \times A$ to $D$ exhibiting $D$ as the commutative duplicate of $A$:
$a \circ b = b \circ a$ for all $a, b$; the elements $a \circ b$ span $D$;
$2 \dim D = \dim A \,(\dim A + 1)$, where the dimension of an infinite-dimensional real vector
space is taken to be $0$; and $(a \circ b) \cdot (c \circ d) = (ab) \circ (cd)$ for all
$a, b, c, d \in A$. Assume $\omega_D(a \circ b) = \omega(a)\,\omega(b)$ for all $a, b \in A$.
Call an algebra $B$ with a linear form $\beta$ a commutative baric algebra when its product is
commutative and $\beta$ is multiplicative and not identically zero, and call it special train
when, with $N = \ker \beta$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{bc : b \in N^k, \ c \in N\}$ for $k \ge 1$, one has
$N^{m+1} = 0$ for some integer $m \ge 0$ and $bw \in N^{k+1}$ for every integer $k \ge 0$, every
$b \in B$ and every $w \in N^{k+1}$. Then:

1. $A$ is a commutative baric algebra with weight $\omega$ and is special train for $\omega$,
   and $x^2 = \omega(x)\, x$ for every $x \in A$;
2. $D$, with the product $\cdot$, is a commutative baric algebra with weight $\omega_D$ and is
   special train for $\omega_D$;
3. every $s \in D$ satisfies the train equation $(s \cdot s) \cdot s = \omega_D(s)\,(s \cdot s)$
   and the Bernstein identity $(s \cdot s) \cdot (s \cdot s) = \omega_D(s)^2\,(s \cdot s)$.

Source: H. Gonshor, *Special train algebras arising in genetics II*, Proc. Edinburgh Math. Soc.
(2) 14 (1965), 333–338, Section 2, p. 333, for the gametic algebra, and Section 3, p. 334, for
the zygotic algebra. M. L. Reed, *Algebraic structure of genetic inheritance*, Bull. Amer. Math.
Soc. (N.S.) 34 (1997), 107–130, Section 1.1, Tables 2 and 3, pp. 108–109, gives the two-allele
case and builds the zygotic algebra from the gametic one by commutative duplication, and
Section 3.4, p. 116, says that the basic gametic algebras have the special train property.
I. M. H. Etherington, *Duplication of linear algebras*, Proc. Edinburgh Math. Soc. (2) 6 (1941),
222–230, Section 4(b), p. 230, says that the special train claim made for the basic genetic
algebras on p. 247 of his *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258
(not read; unverified), refers to the gametic ones. Yu. I. Lyubich, *A new advance in the
Bernstein problem in mathematical genetics*, Stony Brook IMS Preprint 1996/9,
arXiv:math/9608212v1 (August 1996), an unrefereed preprint, Section 2, displays (2.12) to
(2.14), states that the two-allele zygotic algebra, which he calls the Mendel algebra, is a
Bernstein algebra. -/
theorem_wanted isSpecialTrain_mendelian_gametic_and_zygotic
    {D : Type*} [AddCommGroup D] [Module ℝ D]
    (mul : A →ₗ[ℝ] A →ₗ[ℝ] A) (ω : A →ₗ[ℝ] ℝ) (hω : ω ≠ 0)
    (hmul : ∀ x y, mul x y = (1 / 2 : ℝ) • (ω y • x + ω x • y))
    (mulD : D →ₗ[ℝ] D →ₗ[ℝ] D) (dup : A →ₗ[ℝ] A →ₗ[ℝ] D) (hdup : IsCommDuplicate mul mulD dup)
    (ωD : D →ₗ[ℝ] ℝ) (hωD : ∀ a b, ωD (dup a b) = ω a * ω b) :
    IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧ (∀ x, mul x x = ω x • x) ∧
    IsCommBaric mulD ωD ∧ IsSpecialTrain mulD ωD ∧
    (∀ x, mulD (mulD x x) x = ωD x • mulD x x) ∧
    ∀ x, mulD (mulD x x) (mulD x x) = ωD x ^ 2 • mulD x x

/-! ## Linked loci and polyploidy -/

/-- **The gametic algebra of two linked loci is a special train algebra, as a statement to
prove.**

I. M. H. Etherington states that the gametic algebra of three linked loci with multiple alleles,
set up in his *Genetic algebras*, is a commutative special train algebra, and brings it to the
canonical form of special train algebras. The works read do not treat two linked loci: the
source does not prove the statement below, the two-locus analogue, with the recombination
fraction $r$ a free real parameter.

Let $I_1$ and $I_2$ be nonempty finite sets, the alleles at two linked autosomal loci, and let
$r \in \mathbb{R}$ be the recombination fraction. A gamete is a pair $g = (g_1, g_2)$ with
$g_1 \in I_1$ and $g_2 \in I_2$. Let $V$ be the real vector space of real functions on gametes,
with weight $\omega(x) = \sum_g x(g)$, and for $x \in V$ let
$x^{(1)}(i) = \sum_{j \in I_2} x(i, j)$ and $x^{(2)}(j) = \sum_{i \in I_1} x(i, j)$ be its two
marginals. For $x, y \in V$ define $x \ast y \in V$ by
$$(x \ast y)(g) = \tfrac{1 - r}{2} \bigl(x(g)\, \omega(y) + \omega(x)\, y(g)\bigr)
  + \tfrac{r}{2} \bigl(x^{(1)}(g_1)\, y^{(2)}(g_2) + y^{(1)}(g_1)\, x^{(2)}(g_2)\bigr).$$
Let $N = \ker \omega$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{a \ast b : a \in N^k, \ b \in N\}$ for $k \ge 1$. Then:

1. the map $(x, y) \mapsto x \ast y$ is bilinear;
2. with this product, $V$ is a commutative baric algebra with weight $\omega$, that is,
   $x \ast y = y \ast x$ and $\omega(x \ast y) = \omega(x)\,\omega(y)$ for all $x, y \in V$ and
   $\omega$ is not identically zero;
3. $V$ is special train: $N^{m+1} = 0$ for some integer $m \ge 0$, and $a \ast w \in N^{k+1}$
   for every integer $k \ge 0$, every $a \in V$ and every $w \in N^{k+1}$;
4. $N^3 = 0$;
5. $a \ast z = \tfrac{1 - r}{2}\, z$ for every $a \in V$ with $\omega(a) = 1$ and every
   $z \in N^2$;
6. (Linkage disequilibrium.) If $r \ne 0$, then $z \in V$ lies in $N^2$ if and only if both
   marginals of $z$ vanish: $\sum_j z(i, j) = 0$ for every $i \in I_1$ and
   $\sum_i z(i, j) = 0$ for every $j \in I_2$.

Source: I. M. H. Etherington, *Special train algebras*, Quart. J. Math. Oxford Ser. 12 (1941),
1–8, Section 5, p. 6, for three linked loci, brought there to the canonical form of its
Section 3, pp. 2–4; Etherington takes that algebra from his *Genetic algebras*, Proc. Roy. Soc.
Edinburgh 59 (1939), 242–258, Section 14, display (14.3) (not read; unverified).
Special train algebras are defined as in M. L. Reed, *Algebraic structure of genetic
inheritance*, Bull. Amer. Math. Soc. (N.S.) 34 (1997), 107–130, Definition 3.2, p. 116. -/
theorem_wanted isSpecialTrain_twoLocus_gametic {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (r : ℝ) :
    let gameticMul : (ι₁ × ι₂ → ℝ) → (ι₁ × ι₂ → ℝ) → ι₁ × ι₂ → ℝ := fun x y g =>
      (1 - r) / 2 * (x g * (∑ h, y h) + (∑ h, x h) * y g) +
        r / 2 * ((∑ j, x (g.1, j)) * (∑ i, y (i, g.2)) + (∑ j, y (g.1, j)) * (∑ i, x (i, g.2)))
    (∃ mul : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ),
      ∀ x y, mul x y = gameticMul x y) ∧
    ∀ (mul : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ) →ₗ[ℝ] (ι₁ × ι₂ → ℝ))
      (ω : (ι₁ × ι₂ → ℝ) →ₗ[ℝ] ℝ),
      (∀ x y, mul x y = gameticMul x y) → (∀ x, ω x = ∑ g, x g) →
      let NPow : ℕ → Submodule ℝ (ι₁ × ι₂ → ℝ) := fun k =>
        (fun P : Submodule ℝ (ι₁ × ι₂ → ℝ) => Submodule.map₂ mul P (LinearMap.ker ω))^[k]
          (LinearMap.ker ω)
      IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧
        NPow 2 = ⊥ ∧
        (∀ a, ω a = 1 → ∀ z ∈ NPow 1, mul a z = ((1 - r) / 2) • z) ∧
        (r ≠ 0 → ∀ z : ι₁ × ι₂ → ℝ, z ∈ NPow 1 ↔
          (∀ i, ∑ j, z (i, j) = 0) ∧ ∀ j, ∑ i, z (i, j) = 0)

/-- **Gametic algebras of autopolyploids are special train algebras, as a statement to prove.**

H. Gonshor states that the gametic algebra of a $2m$-ploid locus with two alleles is a special
train algebra, and, in a sequel, states this for any number of alleles and gives an explicit
basis of each principal power of the ideal of elements of weight zero; statements 4 and 5 below
count the elements of that basis for two alleles. Here the result is in the form to prove.

Let $m \ge 0$ be an integer, and consider a locus of a $2m$-ploid organism with two alleles
under random chromosome segregation: a gamete carries $m$ chromosomes, and gamete
$k \in \{0, \dots, m\}$ carries $k$ copies of the first allele. Let $V = \mathbb{R}^{m+1}$, with
coordinates indexed by $\{0, \dots, m\}$, and weight $\omega(x) = \sum_{k=0}^m x_k$. For
$x, y \in V$ define $x \ast y \in V$ by
$$(x \ast y)_k = \sum_{i=0}^m \sum_{j=0}^m x_i\, y_j\,
  \frac{\binom{i + j}{k} \binom{2m - i - j}{m - k}}{\binom{2m}{m}},$$
where $\binom{a}{b} = 0$ when $b > a$. Let $N = \ker \omega$, $N^1 = N$ and
$N^{k+1} = \operatorname{span}\{a \ast b : a \in N^k, \ b \in N\}$ for $k \ge 1$. Then:

1. the map $(x, y) \mapsto x \ast y$ is bilinear;
2. with this product, $V$ is a commutative baric algebra with weight $\omega$, that is,
   $x \ast y = y \ast x$ and $\omega(x \ast y) = \omega(x)\,\omega(y)$ for all $x, y \in V$ and
   $\omega$ is not identically zero;
3. $V$ is special train: $N^{n+1} = 0$ for some integer $n \ge 0$, and $a \ast w \in N^{k+1}$
   for every integer $k \ge 0$, every $a \in V$ and every $w \in N^{k+1}$;
4. $N^{m+1} = 0$;
5. $\dim N^{k+1} = m - k$ for every integer $k$ with $0 \le k \le m$.

Source: H. Gonshor, *Special train algebras arising in genetics*, Proc. Edinburgh Math. Soc. (2)
12 (1960), 41–53, Section 6, p. 45, for the multiplication table, with his $n$ for $m$, and
Lemma 6.2 and Theorem 6.1, p. 47, for the special train property. H. Gonshor, *Special train
algebras arising in genetics II*, Proc. Edinburgh Math. Soc. (2) 14 (1965), 333–338, Section 5,
Theorem 5.3 and the paragraph after it, p. 337, for any number of alleles and for the basis of
each power of the ideal of elements of weight zero. -/
theorem_wanted isSpecialTrain_polyploid_gametic (m : ℕ) :
    let gameticMul : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x y k =>
      ∑ i, ∑ j, x i * y j *
        (((((i : ℕ) + (j : ℕ)).choose (k : ℕ) *
            (2 * m - ((i : ℕ) + (j : ℕ))).choose (m - (k : ℕ)) : ℕ) : ℝ) /
          ((2 * m).choose m : ℝ))
    (∃ mul : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
      ∀ x y, mul x y = gameticMul x y) ∧
    ∀ (mul : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
      (ω : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ),
      (∀ x y, mul x y = gameticMul x y) → (∀ x, ω x = ∑ k, x k) →
      let NPow : ℕ → Submodule ℝ (Fin (m + 1) → ℝ) := fun k =>
        (fun P : Submodule ℝ (Fin (m + 1) → ℝ) => Submodule.map₂ mul P (LinearMap.ker ω))^[k]
          (LinearMap.ker ω)
      IsCommBaric mul ω ∧ IsSpecialTrain mul ω ∧
        NPow m = ⊥ ∧
        ∀ k : ℕ, k ≤ m → Module.finrank ℝ (NPow k) = m - k

end WantedExt.Biology.AlgebraicPopulationGeneticsWanted
