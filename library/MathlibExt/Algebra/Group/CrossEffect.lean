/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Pointed maps of degree `n`

Let $A$ be a commutative monoid and $B$ a commutative group, both written additively, and
$f \colon A \to B$ a map. For
$n \ge 0$, Moret-Bailly's operator $\mathcal{D}_n$ gives the map
$\mathcal{D}_n(f) \colon A^n \to B$,

$$\mathcal{D}_n(f)(x_1, \dots, x_n) = \sum_{\emptyset \ne I \subseteq \{1, \dots, n\}}
(-1)^{n + \# I} f(x_I), \qquad x_I = \sum_{i \in I} x_i,$$

so that $\mathcal{D}_0(f) = 0$, $\mathcal{D}_1(f) = f$ and
$\mathcal{D}_2(f)(x, y) = f(x + y) - f(x) - f(y)$. The map $f$ is *pointed of degree $n$* if
$\mathcal{D}_{n+1}(f) = 0$. Such maps form a subgroup $\operatorname{Hom}^{(n)}(A, B)$ of the group
of all maps $A \to B$; the pointed maps of degree $1$ are the additive homomorphisms, and
$x \mapsto \beta(x, x)$ is pointed of degree $2$ for a biadditive map $\beta$. For $G$ a
commutative group written multiplicatively, such as the units of a ring, the same definitions give
the subgroup $\operatorname{Hom}^{(n)}(A, G)$ of maps $A \to G$.

## Main definitions

* `crossEffect n f`: the map $\mathcal{D}_n(f) \colon A^n \to B$.
* `IsPointedOfDegree n f`: $\mathcal{D}_{n+1}(f) = 0$.
* `pointedMapsOfDegree n A B`: the subgroup $\operatorname{Hom}^{(n)}(A, B)$ of `A → B`.
* `mulCrossEffect`, `IsMulPointedOfDegree`, `mulPointedMapsOfDegree`: the same for a commutative
  group `G` written multiplicatively.

## Main results

* `crossEffect_succ_cons`, `crossEffect_cons_cons`: recursions for $\mathcal{D}_n$.
* `crossEffect_eq_foldl_fwdDiff`: $\mathcal{D}_n(f)(x) = (\Delta_{x_n} \cdots \Delta_{x_1} f)(0) -
  (-1)^n f(0)$, with the forward differences $\Delta_h f(t) = f(t + h) - f(t)$ of `fwdDiff`.
* `IsPointedOfDegree.map_zero`: a pointed map of degree $n$ vanishes at $0$.
* `isPointedOfDegree_succ_iff`: $f$ is pointed of degree $n + 1$ if and only if, for every $a$,
  $t \mapsto f(a + t) - f(a) - f(t)$ is pointed of degree $n$.
* `IsPointedOfDegree.mono`: a pointed map of degree $m$ is pointed of degree $n$ for $m \le n$.
* `isPointedOfDegree_one_iff`, `AddMonoidHom.isPointedOfDegree_two_apply_self`,
  `QuadraticMap.isPointedOfDegree_two`.

## References

* L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), Chapter I,
  Definition 1.1, p. 12, the properties 1.2.1–1.2.4, pp. 12–13, and 1.3, p. 13. Moret-Bailly
  takes $A$ to be a commutative group as well; his setting is the special case of a group $A$.
  Only the target $B$ (or $G$) needs to be a group here.
-/

@[expose] public section

open Finset

variable {A A' B B' : Type*} [AddCommMonoid A] [AddCommMonoid A'] [AddCommGroup B]
  [AddCommGroup B']

/-- **Moret-Bailly's operator $\mathcal{D}_n$.** For a commutative monoid $A$, a commutative
group $B$, a map $f \colon A \to B$ and $x = (x_1, \dots, x_n) \in A^n$,

$$\mathcal{D}_n(f)(x) = \sum_{\emptyset \ne I \subseteq \{1, \dots, n\}}
(-1)^{n + \# I} f\Bigl(\sum_{i \in I} x_i\Bigr).$$

The empty set is left out of the sum, so `crossEffect 0 f = 0`; for $f(0) = 0$ this is the sum
over all $I$ (`crossEffect_eq_sum_sub`). Moret-Bailly's definition, for a commutative group $A$,
is the special case of a group $A$. -/
def crossEffect (n : ℕ) (f : A → B) (x : Fin n → A) : B :=
  ∑ I : Finset (Fin n) with I.Nonempty, ((-1 : ℤ) ^ (n + #I)) • f (∑ i ∈ I, x i)

/-- $\mathcal{D}_n(f)(x)$ is the sum over all $I \subseteq \{1, \dots, n\}$, the empty one
included, minus $(-1)^n f(0)$. -/
theorem crossEffect_eq_sum_sub (n : ℕ) (f : A → B) (x : Fin n → A) :
    crossEffect n f x =
      ∑ I : Finset (Fin n), ((-1 : ℤ) ^ (n + #I)) • f (∑ i ∈ I, x i) - ((-1 : ℤ) ^ n) • f 0 := by
  have h : (univ : Finset (Finset (Fin n))).filter (fun I => ¬ I.Nonempty) = {∅} := by
    ext I
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [crossEffect, ← sum_filter_add_sum_filter_not univ Finset.Nonempty, h]
  simp

private theorem sum_succ_cons (n : ℕ) (f : A → B) (a : A) (x : Fin n → A) :
    ∑ I : Finset (Fin (n + 1)),
        ((-1 : ℤ) ^ (n + 1 + #I)) • f (∑ i ∈ I, (Fin.cons a x : Fin (n + 1) → A) i) =
      ∑ I : Finset (Fin n), ((-1 : ℤ) ^ (n + #I)) • f (a + ∑ i ∈ I, x i) -
        ∑ I : Finset (Fin n), ((-1 : ℤ) ^ (n + #I)) • f (∑ i ∈ I, x i) := by
  classical
  have hmap : ∀ e : Fin n ↪ Fin (n + 1), ((univ : Finset (Fin n)).map e).powerset =
      (univ : Finset (Finset (Fin n))).map (Finset.mapEmbedding e).toEmbedding := fun e => by
    ext t
    simp only [mem_powerset, subset_map_iff, subset_univ, true_and, mem_map, mem_univ,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  rw [← Finset.powerset_univ, Fin.univ_succ, Finset.cons_eq_insert,
    sum_powerset_insert (by simp), hmap, sum_map, sum_map, sub_eq_neg_add, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun I _ => ?_ <;>
    simp [Finset.sum_insert, Finset.card_insert_of_notMem, Fin.succ_ne_zero, pow_succ, pow_add]

/-- **The recursion in the first variable.**
$\mathcal{D}_{n+1}(f)(a, x) = \mathcal{D}_n(f(a + \cdot))(x) - \mathcal{D}_n(f)(x) +
(-1)^n f(a)$. -/
theorem crossEffect_succ_cons (n : ℕ) (f : A → B) (a : A) (x : Fin n → A) :
    crossEffect (n + 1) f (Fin.cons a x) =
      crossEffect n (fun t => f (a + t)) x - crossEffect n f x + ((-1 : ℤ) ^ n) • f a := by
  rw [crossEffect_eq_sum_sub, sum_succ_cons, crossEffect_eq_sum_sub, crossEffect_eq_sum_sub]
  simp only [add_zero, pow_succ, mul_neg, mul_one, neg_smul]
  abel

private theorem sum_eq_foldl_fwdDiff (n : ℕ) (f : A → B) (x : Fin n → A) :
    ∑ I : Finset (Fin n), ((-1 : ℤ) ^ (n + #I)) • f (∑ i ∈ I, x i) =
      (List.ofFn x).foldl (fun g h => fwdDiff h g) f 0 := by
  induction n generalizing f with
  | zero => simp [Finset.univ_unique, Finset.eq_empty_of_isEmpty]
  | succ n ih =>
    obtain ⟨a, y, rfl⟩ : ∃ a y, x = Fin.cons a y := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [sum_succ_cons, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.foldl_cons]
    rw [← ih, ← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    simp only [fwdDiff, smul_sub, add_comm]

/-- **$\mathcal{D}_n$ and iterated forward differences.** With the forward difference
$\Delta_h f(t) = f(t + h) - f(t)$ (`fwdDiff`),
$\mathcal{D}_n(f)(x_1, \dots, x_n) = (\Delta_{x_n} \cdots \Delta_{x_1} f)(0) - (-1)^n f(0)$. -/
theorem crossEffect_eq_foldl_fwdDiff (n : ℕ) (f : A → B) (x : Fin n → A) :
    crossEffect n f x =
      (List.ofFn x).foldl (fun g h => fwdDiff h g) f 0 - ((-1 : ℤ) ^ n) • f 0 := by
  rw [crossEffect_eq_sum_sub, sum_eq_foldl_fwdDiff]

@[simp]
theorem crossEffect_zero (f : A → B) (x : Fin 0 → A) : crossEffect 0 f x = 0 := by
  simp [crossEffect_eq_sum_sub, Finset.univ_unique, Finset.eq_empty_of_isEmpty]

/-- $\mathcal{D}_1(f) = f$. -/
@[simp]
theorem crossEffect_one (f : A → B) (x : Fin 1 → A) : crossEffect 1 f x = f (x 0) := by
  rw [← Fin.cons_self_tail x, crossEffect_succ_cons]
  simp

/-- $\mathcal{D}_2(f)(x_1, x_2) = f(x_1 + x_2) - f(x_1) - f(x_2)$. -/
theorem crossEffect_two (f : A → B) (x : Fin 2 → A) :
    crossEffect 2 f x = f (x 0 + x 1) - f (x 0) - f (x 1) := by
  rw [← Fin.cons_self_tail x, crossEffect_succ_cons]
  simp [Fin.tail]
  abel

/-- **Additivity.** $\mathcal{D}_n(f + g) = \mathcal{D}_n(f) + \mathcal{D}_n(g)$. -/
theorem crossEffect_add (n : ℕ) (f g : A → B) (x : Fin n → A) :
    crossEffect n (f + g) x = crossEffect n f x + crossEffect n g x := by
  simp [crossEffect, sum_add_distrib, smul_add]

theorem crossEffect_neg (n : ℕ) (f : A → B) (x : Fin n → A) :
    crossEffect n (-f) x = -crossEffect n f x := by
  simp [crossEffect, sum_neg_distrib, smul_neg]

theorem crossEffect_sub (n : ℕ) (f g : A → B) (x : Fin n → A) :
    crossEffect n (f - g) x = crossEffect n f x - crossEffect n g x := by
  simp [crossEffect, sum_sub_distrib, smul_sub]

@[simp]
theorem crossEffect_zero_fun (n : ℕ) (x : Fin n → A) : crossEffect n (0 : A → B) x = 0 := by
  simp [crossEffect]

/-- $\mathcal{D}_{n+1}$ of the constant map $c$ is the constant $(-1)^n c$. -/
theorem crossEffect_const (n : ℕ) (c : B) (x : Fin (n + 1) → A) :
    crossEffect (n + 1) (fun _ => c) x = ((-1 : ℤ) ^ n) • c := by
  rw [← Fin.cons_self_tail x, crossEffect_succ_cons]
  simp

/-- $\mathcal{D}_{n+1}(f)(0, \dots, 0) = (-1)^n f(0)$. -/
theorem crossEffect_succ_zero (n : ℕ) (f : A → B) :
    crossEffect (n + 1) f 0 = ((-1 : ℤ) ^ n) • f 0 := by
  rw [← Fin.cons_self_tail (0 : Fin (n + 1) → A), crossEffect_succ_cons]
  simp

/-- $\mathcal{D}_{n+2}(f)(a, x) = \mathcal{D}_{n+1}(g)(x)$ for $g(t) = f(a + t) - f(a) - f(t)$,
that is, $g = \mathcal{D}_2(f)(a, \cdot)$. -/
theorem crossEffect_succ_succ_cons (n : ℕ) (f : A → B) (a : A) (x : Fin (n + 1) → A) :
    crossEffect (n + 2) f (Fin.cons a x) =
      crossEffect (n + 1) (fun t => f (a + t) - f a - f t) x := by
  have h : (fun t => f (a + t) - f a - f t) = (fun t => f (a + t)) - (fun _ => f a) - f := rfl
  rw [crossEffect_succ_cons, h, crossEffect_sub, crossEffect_sub, crossEffect_const]
  simp only [pow_succ, mul_neg, mul_one, neg_smul]
  abel

/-- **Moret-Bailly's relation (1.2.4.1)**, in the first two variables:
$\mathcal{D}_{n+2}(f)(a, b, x) = \mathcal{D}_{n+1}(f)(a + b, x) - \mathcal{D}_{n+1}(f)(a, x) -
\mathcal{D}_{n+1}(f)(b, x)$. -/
theorem crossEffect_cons_cons (n : ℕ) (f : A → B) (a b : A) (x : Fin n → A) :
    crossEffect (n + 2) f (Fin.cons a (Fin.cons b x)) =
      crossEffect (n + 1) f (Fin.cons (a + b) x) - crossEffect (n + 1) f (Fin.cons a x) -
        crossEffect (n + 1) f (Fin.cons b x) := by
  simp only [crossEffect_succ_cons, add_assoc, pow_succ, mul_neg, mul_one, neg_smul]
  abel

/-- **Symmetry.** $\mathcal{D}_n(f)$ is invariant under permutations of its variables. -/
theorem crossEffect_comp_perm (n : ℕ) (f : A → B) (x : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    crossEffect n f (x ∘ σ) = crossEffect n f x := by
  simp only [crossEffect_eq_sum_sub]
  congr 1
  exact Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun I => by
    simp [Equiv.finsetCongr_apply, Finset.sum_map]

/-- **Functoriality in the source.** $\mathcal{D}_n(f \circ \varphi)(x) =
\mathcal{D}_n(f)(\varphi(x_1), \dots, \varphi(x_n))$ for an additive homomorphism $\varphi$. -/
theorem crossEffect_comp_addMonoidHom (n : ℕ) (f : A → B) (φ : A' →+ A) (x : Fin n → A') :
    crossEffect n (f ∘ φ) x = crossEffect n f (φ ∘ x) := by
  simp [crossEffect, map_sum]

/-- **Functoriality in the target.** $\mathcal{D}_n(\psi \circ f) = \psi \circ \mathcal{D}_n(f)$
for an additive homomorphism $\psi$. -/
theorem map_crossEffect (n : ℕ) (f : A → B) (ψ : B →+ B') (x : Fin n → A) :
    ψ (crossEffect n f x) = crossEffect n (ψ ∘ f) x := by
  simp [crossEffect, map_sum, map_zsmul]

/-- **Pointed maps of degree $n$.** A map $f \colon A \to B$ from a commutative monoid to a
commutative group is pointed of degree $n$ if $\mathcal{D}_{n+1}(f) = 0$. -/
def IsPointedOfDegree (n : ℕ) (f : A → B) : Prop :=
  crossEffect (n + 1) f = 0

variable {n : ℕ} {f g : A → B}

/-- A pointed map of degree $n$ vanishes at $0$, as $\mathcal{D}_{n+1}(f)(0, \dots, 0) =
(-1)^n f(0)$. -/
theorem IsPointedOfDegree.map_zero (h : IsPointedOfDegree n f) : f 0 = 0 := by
  have h0 := congrFun h 0
  rw [crossEffect_succ_zero, Pi.zero_apply] at h0
  rcases neg_one_pow_eq_or ℤ n with h1 | h1 <;> simpa [h1] using h0

theorem isPointedOfDegree_zero_iff : IsPointedOfDegree 0 f ↔ f = 0 := by
  refine ⟨fun h => funext fun a => ?_, fun h => funext fun x => by simp [h]⟩
  simpa using congrFun h fun _ => a

/-- $f$ is pointed of degree $n + 1$ if and only if, for every $a$, the map
$t \mapsto f(a + t) - f(a) - f(t)$ is pointed of degree $n$. -/
theorem isPointedOfDegree_succ_iff :
    IsPointedOfDegree (n + 1) f ↔ ∀ a, IsPointedOfDegree n (fun t => f (a + t) - f a - f t) := by
  refine ⟨fun h a => funext fun x => ?_, fun h => funext fun x => ?_⟩
  · rw [← crossEffect_succ_succ_cons]
    exact congrFun h _
  · rw [← Fin.cons_self_tail x]
    exact (crossEffect_succ_succ_cons n f (x 0) (Fin.tail x)).trans (congrFun (h (x 0)) _)

/-- The pointed maps of degree $1$ are the additive maps. -/
theorem isPointedOfDegree_one_iff : IsPointedOfDegree 1 f ↔ ∀ a b, f (a + b) = f a + f b := by
  simp only [isPointedOfDegree_succ_iff, isPointedOfDegree_zero_iff, funext_iff, Pi.zero_apply,
    sub_sub, sub_eq_zero]

/-- A pointed map of degree $n$ is pointed of degree $n + 1$. -/
theorem IsPointedOfDegree.succ (h : IsPointedOfDegree n f) : IsPointedOfDegree (n + 1) f := by
  induction n generalizing f with
  | zero =>
    rw [isPointedOfDegree_zero_iff] at h
    simp [h, isPointedOfDegree_one_iff]
  | succ n ih => exact isPointedOfDegree_succ_iff.2 fun a => ih (isPointedOfDegree_succ_iff.1 h a)

/-- A pointed map of degree $m$ is pointed of degree $n$ for every $n \ge m$. -/
theorem IsPointedOfDegree.mono {m : ℕ} (h : IsPointedOfDegree m f) (hmn : m ≤ n) :
    IsPointedOfDegree n f := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

theorem isPointedOfDegree_zero_fun (n : ℕ) : IsPointedOfDegree n (0 : A → B) :=
  funext fun x => by simp

theorem IsPointedOfDegree.add (hf : IsPointedOfDegree n f) (hg : IsPointedOfDegree n g) :
    IsPointedOfDegree n (f + g) :=
  funext fun x => by simp [crossEffect_add, congrFun hf x, congrFun hg x]

theorem IsPointedOfDegree.neg (hf : IsPointedOfDegree n f) : IsPointedOfDegree n (-f) :=
  funext fun x => by simp [crossEffect_neg, congrFun hf x]

/-- An additive homomorphism is pointed of degree $1$. -/
theorem AddMonoidHom.isPointedOfDegree_one (φ : A →+ B) : IsPointedOfDegree 1 φ :=
  isPointedOfDegree_one_iff.2 (map_add φ)

/-- For a biadditive map $\beta \colon A \times A \to B$, the map $x \mapsto \beta(x, x)$ is
pointed of degree $2$. -/
theorem AddMonoidHom.isPointedOfDegree_two_apply_self (β : A →+ A →+ B) :
    IsPointedOfDegree 2 (fun x => β x x) :=
  isPointedOfDegree_succ_iff.2 fun a => isPointedOfDegree_one_iff.2 fun s t => by
    simp only [map_add, AddMonoidHom.add_apply]
    abel

/-- A quadratic map is pointed of degree $2$. -/
theorem QuadraticMap.isPointedOfDegree_two {R : Type*} [CommSemiring R] [Module R A] [Module R B]
    (Q : QuadraticMap R A B) : IsPointedOfDegree 2 Q := by
  obtain ⟨β, hβ⟩ := Q.exists_companion
  refine isPointedOfDegree_succ_iff.2 fun a => isPointedOfDegree_one_iff.2 fun s t => ?_
  simp only [hβ, map_add]
  abel

/-- **The group $\operatorname{Hom}^{(n)}(A, B)$** of the pointed maps of degree $n$ from a
commutative monoid $A$ to a commutative group $B$, a subgroup of the group of all maps
$A \to B$. -/
def pointedMapsOfDegree (n : ℕ) (A B : Type*) [AddCommMonoid A] [AddCommGroup B] :
    AddSubgroup (A → B) where
  carrier := {f | IsPointedOfDegree n f}
  add_mem' := IsPointedOfDegree.add
  zero_mem' := isPointedOfDegree_zero_fun n
  neg_mem' := IsPointedOfDegree.neg

@[simp]
theorem mem_pointedMapsOfDegree : f ∈ pointedMapsOfDegree n A B ↔ IsPointedOfDegree n f :=
  Iff.rfl

theorem pointedMapsOfDegree_mono : Monotone (pointedMapsOfDegree · A B) :=
  fun _ _ hmn _ hf => IsPointedOfDegree.mono hf hmn

@[simp]
theorem pointedMapsOfDegree_zero : pointedMapsOfDegree 0 A B = ⊥ := by
  ext f
  simp [isPointedOfDegree_zero_iff]

section Mul

variable {G : Type*} [CommGroup G]

/-- **Moret-Bailly's operator $\mathcal{D}_n$**, for a map $f \colon A \to G$ to a commutative
group $G$ written multiplicatively: for $x = (x_1, \dots, x_n) \in A^n$,

$$\mathcal{D}_n(f)(x) = \prod_{\emptyset \ne I \subseteq \{1, \dots, n\}}
f\Bigl(\sum_{i \in I} x_i\Bigr)^{(-1)^{n + \# I}}.$$ -/
def mulCrossEffect (n : ℕ) (f : A → G) (x : Fin n → A) : G :=
  ∏ I : Finset (Fin n) with I.Nonempty, f (∑ i ∈ I, x i) ^ ((-1 : ℤ) ^ (n + #I))

theorem mulCrossEffect_eq_toMul (n : ℕ) (f : A → G) (x : Fin n → A) :
    mulCrossEffect n f x = (crossEffect n (Additive.ofMul ∘ f) x).toMul := by
  simp [mulCrossEffect, crossEffect]

/-- **Additivity.** $\mathcal{D}_n(f g) = \mathcal{D}_n(f) \mathcal{D}_n(g)$. -/
theorem mulCrossEffect_mul (n : ℕ) (f g : A → G) (x : Fin n → A) :
    mulCrossEffect n (f * g) x = mulCrossEffect n f x * mulCrossEffect n g x := by
  simp [mulCrossEffect, prod_mul_distrib, mul_zpow]

theorem mulCrossEffect_inv (n : ℕ) (f : A → G) (x : Fin n → A) :
    mulCrossEffect n f⁻¹ x = (mulCrossEffect n f x)⁻¹ := by
  simp [mulCrossEffect, prod_inv_distrib]

/-- **Pointed maps of degree $n$** to a commutative group $G$ written multiplicatively:
$\mathcal{D}_{n+1}(f) = 1$. -/
def IsMulPointedOfDegree (n : ℕ) (f : A → G) : Prop :=
  mulCrossEffect (n + 1) f = 1

variable {f g : A → G}

theorem isMulPointedOfDegree_iff :
    IsMulPointedOfDegree n f ↔ IsPointedOfDegree n (Additive.ofMul ∘ f) := by
  simp only [IsMulPointedOfDegree, IsPointedOfDegree, funext_iff, mulCrossEffect_eq_toMul,
    Pi.one_apply, Pi.zero_apply, toMul_eq_one]

/-- A pointed map of degree $n$ takes the value $1$ at $0$. -/
theorem IsMulPointedOfDegree.map_zero (h : IsMulPointedOfDegree n f) : f 0 = 1 := by
  simpa using (isMulPointedOfDegree_iff.1 h).map_zero

/-- The pointed maps of degree $1$ are the homomorphisms. -/
theorem isMulPointedOfDegree_one_iff :
    IsMulPointedOfDegree 1 f ↔ ∀ a b, f (a + b) = f a * f b := by
  simp only [isMulPointedOfDegree_iff, isPointedOfDegree_one_iff, Function.comp_apply,
    ← ofMul_mul, EmbeddingLike.apply_eq_iff_eq]

theorem IsMulPointedOfDegree.mono {m : ℕ} (h : IsMulPointedOfDegree m f) (hmn : m ≤ n) :
    IsMulPointedOfDegree n f :=
  isMulPointedOfDegree_iff.2 ((isMulPointedOfDegree_iff.1 h).mono hmn)

/-- **The group $\operatorname{Hom}^{(n)}(A, G)$** of the pointed maps of degree $n$ from a
commutative monoid $A$ to a commutative group $G$ written multiplicatively, a subgroup of the
group of all maps $A \to G$. -/
def mulPointedMapsOfDegree (n : ℕ) (A G : Type*) [AddCommMonoid A] [CommGroup G] :
    Subgroup (A → G) where
  carrier := {f | IsMulPointedOfDegree n f}
  mul_mem' {f g} hf hg := funext fun x => by
    simp [mulCrossEffect_mul, congrFun hf x, congrFun hg x]
  one_mem' := funext fun x => by simp [mulCrossEffect]
  inv_mem' {f} hf := funext fun x => by simp [mulCrossEffect_inv, congrFun hf x]

@[simp]
theorem mem_mulPointedMapsOfDegree :
    f ∈ mulPointedMapsOfDegree n A G ↔ IsMulPointedOfDegree n f :=
  Iff.rfl

end Mul

end
