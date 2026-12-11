/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.CategoryTheory.Tensor.Fusion

/-! # Fusion ring and fusion rules of a fusion category -/

@[expose] public section

namespace WantedExt.Physics

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MetaMathlibExt
open scoped BigOperators

namespace FusionRingAndRules

/-- **Fusion-ring specification.** Let $F$ be a field and $\mathcal C$ a fusion category over
$F$, of rank $r \ge 1$. Here a fusion category is an abelian, $F$-linear, rigid monoidal,
semisimple category with finite-dimensional Hom spaces, finitely many isomorphism classes of
simple objects and a simple unit (`Fusion F C`), and its rank is the number of those classes
(`Fusion.Rank F C`). Fix a family $(X_a)_a$ of objects of $\mathcal C$ indexed by $0 \le a < r$.
`Data` assumes neither that the $X_a$ are simple nor that they represent every simple object;
those hypotheses belong to the wanted constructor `fusionRingAndRules`. Write
$N_{ab}^c = \dim_F \operatorname{Hom}(X_a \otimes X_b, X_c)$, a natural number, $e_a$ for the
$a$-th standard basis vector of $\mathbb Z^r$, whose coordinates are indexed by $0 \le a < r$,
and $\delta$ for the Kronecker delta.

An element of `Data` consists of a ring structure on $\mathbb Z^r$, a map $a \mapsto a^*$ of the
indices (`dual`) and a ring homomorphism $\rho$ (`represent`) from that ring to the ring of
$r \times r$ integer matrices, such that for all indices $a, b, c, d$ and all
$x, y \in \mathbb Z^r$:

- $\dim_F \operatorname{Hom}(X_a, X_b) = \delta_{ab}$;
- $N_{ab}^c = \dim_F \operatorname{Hom}(X_c, X_a \otimes X_b)$, and $X_a \otimes X_b$ is
  isomorphic to the biproduct of $N_{ab}^c$ copies of $X_c$, over all $c$;
- the ring's zero, addition and negation are those of coordinates, its unit is $e_0$, and its
  product is given by $(xy)_c = \sum_{a,b} x_a y_b N_{ab}^c$;
- $X_{a^*}$ is isomorphic to the left dual and to the right dual of $X_a$, $a^{**} = a$, and the
  map $x \mapsto x^*$ given by $(x^*)_c = x_{c^*}$ satisfies $(xy)^* = y^* x^*$;
- $\sum_e N_{ab}^e N_{ec}^d = \sum_e N_{bc}^e N_{ae}^d$;
- $N_{ab}^c = N_{b c^*}^{a^*} = N_{a^* c}^{b} = N_{b^* a^*}^{c^*}$;
- $N_{0a}^b = N_{a0}^b = \delta_{ab}$ and $N_{ab}^0 = \delta_{a b^*}$;
- $\rho(e_a)$ is the matrix whose entry in row $c$ and column $b$ is $N_{ab}^c$, and
  $\rho(x)\,y = xy$, where a matrix acts on $\mathbb Z^r$ by multiplying column vectors.

Index $0$ is only the ring's unit index here: that $X_0$ is the monoidal unit is the hypothesis
`hUnit` of `fusionRingAndRules`. -/
abbrev Data (F : Type*) [Field F] (C : Type*) [Category C] [Fusion F C]
    (hRank : 1 ≤ Fusion.Rank F C) (X : Fin (Fusion.Rank F C) → C) : Type _ :=
    let I := Fin (Fusion.Rank F C)
    let K := I → ℤ
    let unitIndex : I := ⟨0, hRank⟩
    let basis (a : I) : K := Pi.single a 1
    let N (a b c : I) : ℕ := Module.finrank F ((X a ⊗ X b) ⟶ X c)
    let addCoordinates (x y : K) : K := fun c => x c + y c
    let negCoordinates (x : K) : K := fun c => -x c
    let zeroCoordinates : K := fun _ => 0
    let mulCoordinates (x y : K) : K := fun c => ∑ a, ∑ b, x a * y b * (N a b c : ℤ)
    let matrix (a : I) : Matrix I I ℤ := Matrix.of fun c b => (N a b c : ℤ)
    letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    { data : (Σ R : Ring K, letI := R; (I → I) × (K →+* Matrix I I ℤ)) //
      letI : Ring K := data.1
      let dual := data.2.1
      let represent := data.2.2
      let starCoordinates (x : K) : K := fun c => x (dual c)
      (∀ a b, Module.finrank F (X a ⟶ X b) = if a = b then 1 else 0) ∧
      (∀ a b c, N a b c = Module.finrank F (X c ⟶ (X a ⊗ X b))) ∧
      (∀ a b, Nonempty ((X a ⊗ X b) ≅ biproduct (fun i : Σ c : I, Fin (N a b c) => X i.1))) ∧
      ((0 : K) = zeroCoordinates) ∧
      (∀ x y : K, x + y = addCoordinates x y) ∧
      (∀ x : K, -x = negCoordinates x) ∧
      ((1 : K) = basis unitIndex) ∧
      (∀ x y : K, x * y = mulCoordinates x y) ∧
      (∀ a, Nonempty (X (dual a) ≅ HasLeftDual.leftDual (X a)) ∧
        Nonempty (X (dual a) ≅ HasRightDual.rightDual (X a))) ∧
      Function.Involutive dual ∧
      (∀ x y : K, starCoordinates (x * y) = starCoordinates y * starCoordinates x) ∧
      (∀ a b c d, (∑ e, N a b e * N e c d) = ∑ e, N b c e * N a e d) ∧
      (∀ a b c, N a b c = N b (dual c) (dual a) ∧
        N a b c = N (dual a) c b ∧ N a b c = N (dual b) (dual a) (dual c)) ∧
      (∀ a b, N unitIndex a b = (if a = b then 1 else 0) ∧
        N a unitIndex b = (if a = b then 1 else 0)) ∧
      (∀ a b, N a b unitIndex = if a = dual b then 1 else 0) ∧
      (∀ a, represent (basis a) = matrix a) ∧
      (∀ x y : K, (represent x).mulVec y = x * y) }

variable {F : Type*} [Field F] {C : Type*} [Category C] [Fusion F C]
  {hRank : 1 ≤ Fusion.Rank F C} {X : Fin (Fusion.Rank F C) → C}

local notation "ι" => Fin (Fusion.Rank F C)
local notation "K" => ι → ℤ
local notation "basis" => fun a : ι => (Pi.single a (1 : ℤ) : K)
local notation "N" => fun a b c : ι => Module.finrank F ((X a ⊗ X b) ⟶ X c)

variable (w : Data F C hRank X)

/-- In the setting of `Data`, take a field $F$, a fusion category $\mathcal C$ over $F$ of rank
$r \ge 1$, objects $X_a$ of $\mathcal C$ for $0 \le a < r$, and write
$N_{ab}^c = \dim_F \operatorname{Hom}(X_a \otimes X_b, X_c)$ and $e_a$ for the standard basis
vectors of $\mathbb Z^r$. For every element of `Data` and all indices $a, b$, the product in its
ring structure on $\mathbb Z^r$ is $e_a e_b = \sum_c N_{ab}^c e_c$: the vector with coordinates
$N_{ab}^c$.

Source: Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (2015), Eq. (4.7). -/
theorem basis_mul (w : Data F C hRank X) (a b : ι) :
    letI : Ring K := w.val.1
    basis a * basis b = fun c => (N a b c : ℤ) := by
  dsimp only
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, hmul, _⟩
  rw [hmul]
  funext c
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- In the setting of `Data`, take a field $F$, a fusion category $\mathcal C$ over $F$ of rank
$r \ge 1$ and objects $X_a$ of $\mathcal C$ for $0 \le a < r$. For every element of `Data`, with
index map $a \mapsto a^*$, the map $x \mapsto x^*$ on $\mathbb Z^r$ given by
$(x^*)_c = x_{c^*}$ is an involution: $(x^*)^* = x$ for every $x \in \mathbb Z^r$.

Source: Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (2015), Definition 3.1.3. -/
theorem star_involutive : Function.Involutive (fun (x : K) c => x (w.val.2.1 c)) := by
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, hdual, _⟩
  intro x
  funext c
  exact congrArg x (hdual c)

/-- In the setting of `Data`, take a field $F$, a fusion category $\mathcal C$ over $F$ of rank
$r \ge 1$ and objects $X_a$ of $\mathcal C$ for $0 \le a < r$, and write $e_a$ for the standard
basis vectors of $\mathbb Z^r$. For every element of `Data`, with index map $a \mapsto a^*$, the
map $x \mapsto x^*$ given by $(x^*)_c = x_{c^*}$ sends $e_a$ to $e_{a^*}$ for every index $a$.

Source: Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (2015), Definition 3.1.3
and Proposition 4.9.1. -/
theorem star_basis (a : ι) :
    (fun c => basis a (w.val.2.1 c)) = basis (w.val.2.1 a) := by
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, hdual, _⟩
  funext c
  have heq : w.val.2.1 c = a ↔ c = w.val.2.1 a :=
    ⟨fun h => by rw [← h, hdual c], fun h => by rw [h, hdual a]⟩
  simp [Pi.single_apply, heq]

/-- In the setting of `Data`, take a field $F$, a fusion category $\mathcal C$ over $F$ of rank
$r \ge 1$ and objects $X_a$ of $\mathcal C$ for $0 \le a < r$, write
$N_{ab}^c = \dim_F \operatorname{Hom}(X_a \otimes X_b, X_c)$, and let $N_a$ be the $r \times r$
integer matrix whose entry in row $c$ and column $b$ is $N_{ab}^c$. (`Data` requires its ring
homomorphism to send the $a$-th standard basis vector of $\mathbb Z^r$ to $N_a$.) If `Data` has
an element, then $N_a N_b = \sum_c N_{ab}^c N_c$ for all indices $a, b$.

Derived here, for the integer matrices of the left regular representation. -/
theorem matrix_mul (w : Data F C hRank X) (a b : ι) :
    let M (v : ι) : Matrix ι ι ℤ := Matrix.of fun c j => (N v j c : ℤ)
    M a * M b = ∑ c, (N a b c : ℤ) • M c := by
  intro M
  have hw := w.property
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, hassoc, _⟩
  ext d c
  simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have he : (∑ e, (N a b e : ℤ) * N e c d) = ∑ e, (N b c e : ℤ) * N a e d := by
    exact_mod_cast hassoc a b c d
  rw [he]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end FusionRingAndRules

/-- **Fusion ring and fusion rules of a fusion category.** Let $F$ be an algebraically closed
field and $\mathcal C$ a fusion category over $F$ of rank $r \ge 1$: an abelian, $F$-linear,
rigid monoidal, semisimple category with finite-dimensional Hom spaces, finitely many
isomorphism classes of simple objects and a simple unit (`Fusion F C`), whose rank is the number
of those classes (`Fusion.Rank F C`). Let $(X_a)_a$, indexed by $0 \le a < r$, be simple objects
of $\mathcal C$ such that every simple object is isomorphic to exactly one $X_a$, and such that
$X_0$ is the monoidal unit $\mathbf 1$ itself. Write
$N_{ab}^c = \dim_F \operatorname{Hom}(X_a \otimes X_b, X_c)$, a natural number, $e_a$ for the
$a$-th standard basis vector of $\mathbb Z^r$, and $\delta$ for the Kronecker delta.

The construction gives an element of `FusionRingAndRules.Data`: a ring structure on
$\mathbb Z^r$, a map $a \mapsto a^*$ of the indices and a ring homomorphism $\rho$ from that ring
to the ring of $r \times r$ integer matrices, such that for all indices $a, b, c, d$ and all
$x, y \in \mathbb Z^r$:

- $\dim_F \operatorname{Hom}(X_a, X_b) = \delta_{ab}$;
- $N_{ab}^c = \dim_F \operatorname{Hom}(X_c, X_a \otimes X_b)$, and $X_a \otimes X_b$ is
  isomorphic to the biproduct of $N_{ab}^c$ copies of $X_c$, over all $c$;
- the ring's zero, addition and negation are those of coordinates, its unit is $e_0$, and its
  product is given by $(xy)_c = \sum_{a,b} x_a y_b N_{ab}^c$;
- $X_{a^*}$ is isomorphic to the left dual and to the right dual of $X_a$, $a^{**} = a$, and the
  map $x \mapsto x^*$ given by $(x^*)_c = x_{c^*}$ satisfies $(xy)^* = y^* x^*$;
- $\sum_e N_{ab}^e N_{ec}^d = \sum_e N_{bc}^e N_{ae}^d$;
- $N_{ab}^c = N_{b c^*}^{a^*} = N_{a^* c}^{b} = N_{b^* a^*}^{c^*}$;
- $N_{0a}^b = N_{a0}^b = \delta_{ab}$ and $N_{ab}^0 = \delta_{a b^*}$;
- $\rho(e_a)$ is the matrix whose entry in row $c$ and column $b$ is $N_{ab}^c$, and
  $\rho(x)\,y = xy$, where a matrix acts on $\mathbb Z^r$ by multiplying column vectors.

The coefficients are natural numbers, viewed as integers in the ring and in the matrices, and the
ring is not assumed commutative. The theorems `FusionRingAndRules.basis_mul`,
`FusionRingAndRules.star_involutive`, `FusionRingAndRules.star_basis` and
`FusionRingAndRules.matrix_mul` show that every such element satisfies
$e_a e_b = \sum_c N_{ab}^c e_c$, $(x^*)^* = x$, $e_a^* = e_{a^*}$ and
$N_a N_b = \sum_c N_{ab}^c N_c$, where $N_a = \rho(e_a)$.

The hypothesis `_hSimple`, that each $X_a$ is simple, is the page's and carries a leading
underscore: it follows from `hComplete`, since `Fusion.Rank F C` counts the isomorphism classes
of simple objects.

Source: P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS (2015),
§3.1 (unital based rings), §4.5, Eq. (4.7) and Lemma 4.5.1 (multiplication and associativity),
Proposition 4.8.1 (left and right duals), and §4.9, Proposition 4.9.1 and the subsequent Hom-space
decomposition, <https://doi.org/10.1090/surv/205>. The source does not prove the construction
in this integer-coordinate encoding or state the left regular representation in this bundled
matrix form. -/
public def_wanted fusionRingAndRules (F : Type*) [Field F] [IsAlgClosed F]
    (C : Type*) [Category C] [Fusion F C] (hRank : 1 ≤ Fusion.Rank F C)
    (X : Fin (Fusion.Rank F C) → C) (_hSimple : ∀ a, Simple (X a))
    (hComplete : ∀ Y : C, Simple Y → ∃! a, Nonempty (Y ≅ X a))
    (hUnit : X ⟨0, hRank⟩ = 𝟙_ C) : FusionRingAndRules.Data F C hRank X

end WantedExt.Physics
