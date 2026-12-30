/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Ring.AddAut
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.GeneralizedTorsionFreeProductKourovka16Problem49

/-!
# Strictly isolated abelian normal subgroups without invariant orders (Kourovka Problem 1.49)

A group is an `S`-group when `x = 1` is its only element for which some product
`x * (g₁⁻¹ * x * g₁) * ⋯ * (gₙ⁻¹ * x * gₙ)` is trivial. Kourovka Problem 1.49 is about ordering the
strictly isolated abelian normal subgroups `A` of an `S`-group `G` so that conjugation by the
elements of `G` preserves the order. This file shows that some of them have no such order.

The counterexample is derived here: `A` is the additive group of the integral group ring of the
Hantzsche–Wendt group `Γ`, and `G` is the semidirect product of `A` by a free group on two
generators, which acts by left multiplication through a homomorphism to `Γ`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.49 (A. I. Kokorin) (not read;
unverified). Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record UM-00700044 (`KOU-1.49`)), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.StrictlyIsolatedAbelianInvariantOrderKourovka1Problem49Wanted

/-- **Strictly isolated subgroups.** Write $x^g = g^{-1} x g$ for the conjugates of an element $x$
of a group $G$. A subgroup $H$ of $G$ is strictly isolated when a product
$x \cdot x^{g_1} \cdots x^{g_n}$ with $n \ge 0$ and $x, g_1, \dots, g_n \in G$ can only lie in $H$
if all of its factors $x, x^{g_1}, \dots, x^{g_n}$ do.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.49 (A. I. Kokorin) (not read;
unverified). -/
def IsStrictlyIsolated {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ (x : G) (gs : List G), x * (gs.map fun g => g⁻¹ * x * g).prod ∈ H →
    x ∈ H ∧ ∀ g ∈ gs, g⁻¹ * x * g ∈ H

/-- **S-groups.** A group $G$ is an $S$-group when its trivial subgroup is strictly isolated.
Writing $x^g = g^{-1} x g$, this says that $x = 1$ is the only element of $G$ for which some product
$x \cdot x^{g_1} \cdots x^{g_n}$ with $n \ge 0$ and $g_1, \dots, g_n \in G$ is trivial.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.49 (A. I. Kokorin) (not read;
unverified). -/
def IsSGroup (G : Type) [Group G] : Prop :=
  IsStrictlyIsolated (⊥ : Subgroup G)

/-- **Conjugation-invariant orders on a subgroup.** A subgroup $A$ of a group $G$ has a
conjugation-invariant order when there is a set $P \subseteq A$, the positive cone, such that $P$ is
closed under multiplication, $P$ contains $a$ or $a^{-1}$ for every $a \in A$ and contains both only
for $a = 1$, and $g P g^{-1} \subseteq P$ for every $g \in G$.

If $A$ is abelian, then setting $a \le b$ when $b a^{-1} \in P$ defines a linear order on $A$ that
is compatible with multiplication and preserved by conjugation by every element of $G$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.49 (A. I. Kokorin) (not read;
unverified). -/
def HasConjugationInvariantOrder {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∃ P : Set G, P ⊆ A ∧ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧ (∀ a ∈ P, a⁻¹ ∈ P → a = 1) ∧
    (∀ a ∈ A, a ∈ P ∨ a⁻¹ ∈ P) ∧ ∀ g : G, ∀ a ∈ P, g * a * g⁻¹ ∈ P

/-- **Kourovka Problem 1.49 (invariant orders on strictly isolated abelian normal subgroups).** This
is the proposition that every strictly isolated abelian normal subgroup $A$ of an $S$-group $G$ has
a linear order that is compatible with multiplication and preserved by conjugation by every element
of $G$.

A subgroup $H$ of $G$ is strictly isolated when a product $x \cdot x^{g_1} \cdots x^{g_n}$ of an
element $x \in G$ and finitely many of its conjugates $x^g = g^{-1} x g$ can only lie in $H$ if all
of its factors do, and $G$ is an $S$-group when its trivial subgroup is strictly isolated. The order
is given by its positive cone: a set $P \subseteq A$ that is closed under multiplication, contains
$a$ or $a^{-1}$ for every $a \in A$ and both only for $a = 1$, and satisfies
$g P g^{-1} \subseteq P$ for every $g \in G$. Then $a \le b$ means $b a^{-1} \in P$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.49 (A. I. Kokorin) (not read;
unverified). -/
def strictlyIsolatedAbelianNormalHasInvariantOrder : Prop :=
  ∀ (G : Type) [Group G] (A : Subgroup G), IsSGroup G → A.Normal →
    (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) → IsStrictlyIsolated A → HasConjugationInvariantOrder A

/-! ### The Hantzsche–Wendt group -/

/-- Composition of isometries of the line, where `n` stands for `t ↦ (-1) ^ n * t + n`. -/
private def twist (n m : ℤ) : ℤ := if n % 2 = 0 then n + m else n - m

private theorem twist_assoc (n m k : ℤ) : twist (twist n m) k = twist n (twist m k) := by
  unfold twist; split_ifs <;> omega

private theorem twist_emod (n m : ℤ) : twist n m % 4 = twist (n % 4) (m % 4) % 4 := by
  unfold twist; split_ifs <;> omega

/-- The residues modulo `4` of the coordinates of an element of `HW`. -/
private def residues : Finset (ℤ × ℤ × ℤ) := {(0, 0, 0), (2, 1, 3), (3, 2, 1), (1, 3, 2)}

/-- The Hantzsche–Wendt group: the isometries of space that act on the three coordinates by
`t ↦ (-1) ^ a * t + a`, `t ↦ (-1) ^ b * t + b` and `t ↦ (-1) ^ c * t + c`, where the integers `a`,
`b` and `c` have residues modulo `4` in `residues`. -/
@[ext] private structure HW where
  a : ℤ
  b : ℤ
  c : ℤ
  mem_residues : (a % 4, b % 4, c % 4) ∈ residues

namespace HW

private theorem residue_cases (g : HW) : (g.a % 4 = 0 ∧ g.b % 4 = 0 ∧ g.c % 4 = 0) ∨
    (g.a % 4 = 2 ∧ g.b % 4 = 1 ∧ g.c % 4 = 3) ∨ (g.a % 4 = 3 ∧ g.b % 4 = 2 ∧ g.c % 4 = 1) ∨
    (g.a % 4 = 1 ∧ g.b % 4 = 3 ∧ g.c % 4 = 2) := by
  simpa [residues] using g.mem_residues

private instance instMul : Mul HW := ⟨fun g k => ⟨twist g.a k.a, twist g.b k.b, twist g.c k.c, by
  rw [twist_emod, twist_emod g.b, twist_emod g.c]
  exact (by decide : ∀ s ∈ residues, ∀ t ∈ residues,
    (twist s.1 t.1 % 4, twist s.2.1 t.2.1 % 4, twist s.2.2 t.2.2 % 4) ∈ residues)
    _ g.mem_residues _ k.mem_residues⟩⟩

private instance instOne : One HW := ⟨⟨0, 0, 0, by decide⟩⟩

private instance instInv : Inv HW := ⟨fun g => ⟨if g.a % 2 = 0 then -g.a else g.a,
  if g.b % 2 = 0 then -g.b else g.b, if g.c % 2 = 0 then -g.c else g.c, by
    rcases g.residue_cases with h | h | h | h <;>
      simp only [residues, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
      split_ifs <;> omega⟩⟩

private theorem mul_a (g k : HW) : (g * k).a = if g.a % 2 = 0 then g.a + k.a else g.a - k.a := rfl
private theorem mul_b (g k : HW) : (g * k).b = if g.b % 2 = 0 then g.b + k.b else g.b - k.b := rfl
private theorem mul_c (g k : HW) : (g * k).c = if g.c % 2 = 0 then g.c + k.c else g.c - k.c := rfl
private theorem one_a : (1 : HW).a = 0 := rfl
private theorem one_b : (1 : HW).b = 0 := rfl
private theorem one_c : (1 : HW).c = 0 := rfl
private theorem inv_a (g : HW) : g⁻¹.a = if g.a % 2 = 0 then -g.a else g.a := rfl
private theorem inv_b (g : HW) : g⁻¹.b = if g.b % 2 = 0 then -g.b else g.b := rfl
private theorem inv_c (g : HW) : g⁻¹.c = if g.c % 2 = 0 then -g.c else g.c := rfl

private instance instGroup : Group HW := Group.ofLeftAxioms
  (fun _ _ _ => HW.ext (twist_assoc _ _ _) (twist_assoc _ _ _) (twist_assoc _ _ _))
  (fun _ => by ext <;> simp [mul_a, mul_b, mul_c, one_a, one_b, one_c])
  (fun _ => by
    ext <;> simp only [mul_a, mul_b, mul_c, one_a, one_b, one_c, inv_a, inv_b, inv_c] <;>
      split_ifs <;> omega)

/-- Elements such that `g.a % 4 = 0` are translations, so they commute. -/
private theorem mul_comm_of_translation {g k : HW} (hg : g.a % 4 = 0) (hk : k.a % 4 = 0) :
    g * k = k * g := by
  have h1 := g.residue_cases
  have h2 := k.residue_cases
  ext <;> simp only [mul_a, mul_b, mul_c] <;> split_ifs <;> omega

/-- An element of `HW` over the residues `(2, 1, 3)`. -/
private def x : HW := ⟨2, 1, 3, by decide⟩

/-- An element of `HW` over the residues `(3, 2, 1)`. -/
private def y : HW := ⟨3, 2, 1, by decide⟩

/-- An element of `HW` over the residues `(1, 3, 2)`. -/
private def z : HW := ⟨1, 3, 2, by decide⟩

private def swapFun (g : HW) : HW := ⟨-g.a, -g.c, -g.b, by
  rcases g.residue_cases with h | h | h | h <;>
    simp only [residues, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega⟩

/-- An automorphism of `HW` that changes the sign of the first coordinate. -/
private def swap : HW ≃* HW where
  toFun := swapFun
  invFun := swapFun
  left_inv g := by ext <;> simp [swapFun]
  right_inv g := by ext <;> simp [swapFun]
  map_mul' g k := by
    ext <;> simp only [swapFun, mul_a, mul_b, mul_c] <;> split_ifs <;> omega

private theorem swap_a (g : HW) : (swap g).a = -g.a := rfl

end HW

/-! ### Supports in the group ring of the Hantzsche–Wendt group -/

noncomputable section

open MonoidAlgebra

/-- The integral group ring of the Hantzsche–Wendt group. -/
private abbrev HWRing := MonoidAlgebra ℤ HW

/-- `r` is supported on the elements satisfying `S`. -/
private def Supp (r : HWRing) (S : HW → Prop) : Prop := ∀ g, r.coeff g ≠ 0 → S g

private theorem Supp.mono {r : HWRing} {S S' : HW → Prop} (h : Supp r S) (hS : ∀ g, S g → S' g) :
    Supp r S' :=
  fun g hg => hS g (h g hg)

private theorem Supp.add {r v : HWRing} {S : HW → Prop} (hr : Supp r S) (hv : Supp v S) :
    Supp (r + v) S := by
  intro g hg
  by_contra h
  exact hg (by simp [not_not.mp (mt (hr g) h), not_not.mp (mt (hv g) h)])

private theorem Supp.sub {r v : HWRing} {S : HW → Prop} (hr : Supp r S) (hv : Supp v S) :
    Supp (r - v) S := by
  intro g hg
  by_contra h
  exact hg (by simp [not_not.mp (mt (hr g) h), not_not.mp (mt (hv g) h)])

private theorem Supp.mul {r v : HWRing} {S S' S'' : HW → Prop} (hr : Supp r S) (hv : Supp v S')
    (h : ∀ g k, S g → S' k → S'' (g * k)) : Supp (r * v) S'' := by
  classical
  intro l hl
  obtain ⟨g, hg, k, hk, rfl⟩ :=
    Finset.mem_mul.mp (support_coeff_mul_subset r v (Finsupp.mem_support_iff.mpr hl))
  exact h g k (hr g (Finsupp.mem_support_iff.mp hg)) (hv k (Finsupp.mem_support_iff.mp hk))

private theorem supp_single (g : HW) (n : ℤ) : Supp (single g n) (· = g) := by
  classical
  intro k hk
  by_contra h
  exact hk (by simp [Ne.symm h])

private theorem exists_coeff_ne_zero {r : HWRing} (h : r ≠ 0) : ∃ g, r.coeff g ≠ 0 := by
  by_contra! h'
  exact h (by ext g; simpa using h' g)

private theorem mul_comm_of_supp {r v : HWRing} {S S' : HW → Prop} (hr : Supp r S)
    (hv : Supp v S') (h : ∀ g k, S g → S' k → g * k = k * g) : r * v = v * r := by
  rw [mul_def, mul_def, Finsupp.sum_comm]
  refine Finsupp.sum_congr fun k hk => Finsupp.sum_congr fun g hg => ?_
  rw [h g k (hr g (Finsupp.mem_support_iff.mp hg)) (hv k (Finsupp.mem_support_iff.mp hk)), mul_comm]

/-- The part of `r` supported on the elements satisfying `S`. -/
private def part (S : HW → Prop) (r : HWRing) : HWRing := by
  classical exact .ofCoeff (r.coeff.filter S)

private theorem coeff_part_pos {S : HW → Prop} {r : HWRing} {g : HW} (h : S g) :
    (part S r).coeff g = r.coeff g := by
  classical simp [part, h]

private theorem coeff_part_neg {S : HW → Prop} {r : HWRing} {g : HW} (h : ¬ S g) :
    (part S r).coeff g = 0 := by
  classical simp [part, h]

private theorem supp_part (S : HW → Prop) (r : HWRing) :
    Supp (part S r) (fun g => S g ∧ r.coeff g ≠ 0) := by
  intro g hg
  by_cases h : S g
  · exact ⟨h, by rwa [coeff_part_pos h] at hg⟩
  · exact absurd (coeff_part_neg h) hg

private theorem supp_sub_part (S : HW → Prop) (r : HWRing) :
    Supp (r - part S r) (fun g => ¬ S g ∧ r.coeff g ≠ 0) := by
  intro g hg
  by_cases h : S g
  · exact absurd (by simp [coeff_part_pos h]) hg
  · exact ⟨h, by simpa [coeff_part_neg h] using hg⟩

/-- Let `A` lie in one coset of the group of translations. If the supports of `r` and `v` meet `A`
and `B`, and a product of elements of the two supports can equal a product of elements of `A` and
`B` only if its factors lie in `A` and `B`, then `r * v` has a nonzero coefficient at some product
of elements of `A` and `B`. -/
private theorem exists_coeff_mul_ne_zero {r v : HWRing} (g₀ : HW) (A B : HW → Prop)
    (hA : ∃ g, r.coeff g ≠ 0 ∧ A g) (hB : ∃ k, v.coeff k ≠ 0 ∧ B k)
    (hT : ∀ g, A g → (g₀⁻¹ * g).a % 4 = 0)
    (huniq : ∀ g k g' k', r.coeff g ≠ 0 → v.coeff k ≠ 0 → A g' → B k' → g * k = g' * k' →
      A g ∧ B k) :
    ∃ g k, A g ∧ B k ∧ (r * v).coeff (g * k) ≠ 0 := by
  classical
  -- translations preserve the lexicographic order of the coordinates
  let key (g : HW) : ℤ ×ₗ ℤ ×ₗ ℤ := toLex (g.a, toLex (g.b, g.c))
  have key_inj : Function.Injective key := fun g k h => by
    simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact HW.ext h.1 h.2.1 h.2.2
  have key_mul (t k : HW) (ht : t.a % 4 = 0) : key (t * k) = key t + key k := by
    have := t.residue_cases
    simp only [key, HW.mul_a, HW.mul_b, HW.mul_c, ite_eq_left (show t.a % 2 = 0 by omega),
      ite_eq_left (show t.b % 2 = 0 by omega), ite_eq_left (show t.c % 2 = 0 by omega)]
    rfl
  obtain ⟨g, hg, hgmax⟩ := (r.coeff.support.filter A).exists_max_image (fun g => key (g₀⁻¹ * g))
    (by obtain ⟨g, hg⟩ := hA; exact ⟨g, by simpa using hg⟩)
  obtain ⟨k, hk, hkmax⟩ := (v.coeff.support.filter B).exists_max_image key
    (by obtain ⟨k, hk⟩ := hB; exact ⟨k, by simpa using hk⟩)
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, and_imp] at hg hgmax hk hkmax
  refine ⟨g, k, hg.2, hk.2, ?_⟩
  rw [coeff_mul_mul_of_uniqueMul]
  · exact mul_ne_zero hg.1 hk.1
  intro g' k' hg' hk' h
  rw [Finsupp.mem_support_iff] at hg' hk'
  obtain ⟨hA', hB'⟩ := huniq g' k' g k hg' hk' hg.2 hk.2 h
  have h1 : key (g₀⁻¹ * g') + key k' = key (g₀⁻¹ * g) + key k := by
    rw [← key_mul _ _ (hT _ hA'), ← key_mul _ _ (hT _ hg.2), mul_assoc, h, mul_assoc]
  have h2 := (add_eq_add_iff_eq_and_eq (hgmax g' hg' hA') (hkmax k' hk' hB')).mp h1
  exact ⟨mul_left_cancel (key_inj h2.1), key_inj h2.2⟩

/-- A nonzero element supported on translations is not a left zero divisor. -/
private theorem mul_ne_zero_of_supp {t v : HWRing} (ht : Supp t (·.a % 4 = 0)) (h0 : t ≠ 0)
    (hv : v ≠ 0) : t * v ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_coeff_ne_zero h0
  obtain ⟨k, hk⟩ := exists_coeff_ne_zero hv
  obtain ⟨g, k, -, -, h⟩ := exists_coeff_mul_ne_zero (r := t) (v := v) 1 (·.a % 4 = 0)
    (fun _ => True) ⟨g, hg, ht g hg⟩ ⟨k, hk, trivial⟩ (by simp)
    (fun g _ _ _ hg _ _ _ _ => ⟨ht g hg, trivial⟩)
  rintro h'
  simp [h'] at h

/-! ### Conjugation and norms -/

/-- Conjugation of the group ring by an element of the group. -/
private def cj (p : HW) : HWRing ≃ₐ[ℤ] HWRing := domCongr ℤ ℤ (MulAut.conj p)

private theorem coeff_cj (p : HW) (r : HWRing) (g : HW) :
    (cj p r).coeff g = r.coeff (p⁻¹ * g * p) := by
  simp [cj]

private theorem single_mul_eq (p : HW) (r : HWRing) :
    single p 1 * r = cj p r * single p 1 := by
  ext g
  simp [coeff_cj, mul_assoc]

private theorem cj_mul (p q : HW) (r : HWRing) : cj (p * q) r = cj p (cj q r) := by
  ext g
  simp [coeff_cj, mul_assoc]

private theorem Supp.mul_ker {r v : HWRing} (hr : Supp r (·.a = 0)) (hv : Supp v (·.a = 0)) :
    Supp (r * v) (·.a = 0) :=
  hr.mul hv fun _ _ hg hk => by simp [HW.mul_a, hg, hk]

private theorem Supp.mul_ne_zero {r v : HWRing} (hr : Supp r (·.a = 0)) (h : r ≠ 0) (h' : v ≠ 0) :
    r * v ≠ 0 :=
  mul_ne_zero_of_supp (hr.mono fun g hg => by omega) h h'

private theorem Supp.conj {r : HWRing} (hr : Supp r (·.a = 0)) (p : HW) :
    Supp (cj p r) (·.a = 0) := by
  intro g hg
  have h := hr _ (by simpa [coeff_cj] using hg)
  simp only [HW.mul_a, HW.inv_a] at h
  split_ifs at h <;> omega

private theorem Supp.mul_comm {r v : HWRing} (hr : Supp r (·.a = 0)) (hv : Supp v (·.a = 0)) :
    r * v = v * r :=
  mul_comm_of_supp hr hv fun _ _ hg hk => HW.mul_comm_of_translation (by omega) (by omega)

private theorem Supp.cj_eq {r : HWRing} (hr : Supp r (·.a = 0)) {p : HW} (hp : p.a % 4 = 0) :
    cj p r = r := by
  have h : single p 1 * r = r * single p 1 := mul_comm_of_supp (supp_single p 1) hr
    fun _ _ hg hk => HW.mul_comm_of_translation (by rw [hg, hp]) (by omega)
  rw [single_mul_eq] at h
  have := congrArg (· * single p⁻¹ 1) h
  simpa [mul_assoc, single_mul_single, ← one_def] using this

private theorem Supp.cj_congr {r : HWRing} (hr : Supp r (·.a = 0)) {p q : HW}
    (h : (q⁻¹ * p).a % 4 = 0) : cj p r = cj q r := by
  rw [← mul_inv_cancel_left q p, cj_mul, hr.cj_eq h]

/-- `r` is supported on the elements `g` with `g.a = 0`, and `e` is the largest `g.c`. -/
private def MaxC (r : HWRing) (e : ℤ) : Prop :=
  Supp r (fun g => g.a = 0 ∧ g.c ≤ e) ∧ ∃ g, r.coeff g ≠ 0 ∧ g.c = e

private theorem exists_maxC {r : HWRing} (hr : Supp r (·.a = 0)) (h : r ≠ 0) :
    ∃ e, e % 4 = 0 ∧ MaxC r e := by
  obtain ⟨g, hg⟩ := exists_coeff_ne_zero h
  obtain ⟨g, hg, hmax⟩ := r.coeff.support.exists_max_image (·.c) ⟨g, by simpa using hg⟩
  rw [Finsupp.mem_support_iff] at hg
  refine ⟨g.c, ?_, fun k hk => ⟨hr k hk, hmax k (by simpa using hk)⟩, g, hg, rfl⟩
  have := g.residue_cases
  have := hr g hg
  omega

private theorem MaxC.mul {r v : HWRing} {e e' : ℤ} (hr : MaxC r e) (hv : MaxC v e') :
    MaxC (r * v) (e + e') := by
  have key (g k : HW) (hg : g.a = 0) : (g * k).c = g.c + k.c := by
    have := g.residue_cases
    rw [HW.mul_c, ite_eq_left (by omega)]
  refine ⟨hr.1.mul hv.1 fun g k hg hk => ⟨by simp [HW.mul_a, hg.1, hk.1], ?_⟩, ?_⟩
  · rw [key g k hg.1]
    omega
  obtain ⟨g₀, hg₀, hg₀'⟩ := hr.2
  obtain ⟨g, k, hg, hk, h⟩ := exists_coeff_mul_ne_zero (r := r) (v := v) 1
    (fun g => g.a = 0 ∧ g.c = e) (·.c = e') ⟨g₀, hg₀, (hr.1 _ hg₀).1, hg₀'⟩ hv.2
    (by simp +contextual) fun g k g' k' hg hk hg' hk' h' => by
      have h1 := hr.1 g hg
      have h2 := hv.1 k hk
      have h3 := congrArg HW.c h'
      rw [key g k h1.1, key g' k' hg'.1] at h3
      omega
  exact ⟨g * k, h, by rw [key g k hg.1, hg.2, hk]⟩

private theorem MaxC.unique {r : HWRing} {e e' : ℤ} (h : MaxC r e) (h' : MaxC r e') : e = e' := by
  obtain ⟨g, hg, rfl⟩ := h.2
  obtain ⟨k, hk, rfl⟩ := h'.2
  exact le_antisymm (h'.1 g hg).2 (h.1 k hk).2

private theorem MaxC.conj {r : HWRing} {e : ℤ} (h : MaxC r e) : MaxC (cj HW.z r) e := by
  have hc (g : HW) (hg : g.a = 0) : (HW.z * g * HW.z⁻¹).c = g.c := by
    have := g.residue_cases
    simp only [HW.mul_c, HW.inv_c, HW.z]
    split_ifs <;> omega
  obtain ⟨g, hg, hg'⟩ := h.2
  refine ⟨fun k hk => ⟨(h.1.mono fun _ h => h.1).conj HW.z k hk, ?_⟩, HW.z * g * HW.z⁻¹,
    by simpa [coeff_cj, mul_assoc] using hg, by rw [hc g (h.1 g hg).1, hg']⟩
  have h1 := h.1 (HW.z⁻¹ * k * HW.z) (by simpa [coeff_cj] using hk)
  have h2 := hc _ h1.1
  rw [show HW.z * (HW.z⁻¹ * k * HW.z) * HW.z⁻¹ = k by group] at h2
  exact h2 ▸ h1.2

private theorem supp_z_mul_z : Supp (single (HW.z * HW.z) 1) (·.a = 0) :=
  (supp_single _ _).mono fun g hg => by subst hg; decide

/-- The norm of `c₀ + k * single z 1` is nonzero when `c₀` or `k` is nonzero. -/
private theorem norm_ne_zero {c₀ k : HWRing} (hc₀ : Supp c₀ (·.a = 0)) (hk : Supp k (·.a = 0))
    (h0 : c₀ = 0 → k ≠ 0) :
    c₀ * cj HW.z c₀ - k * cj HW.z k * single (HW.z * HW.z) 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  by_cases h1 : c₀ = 0
  · have h2 := h0 h1
    refine (hk.mul_ker (hk.conj HW.z)).mul_ne_zero (hk.mul_ne_zero h2 (by simpa using h2))
      (v := single (HW.z * HW.z) 1) (by simp) ?_
    rw [← h, h1, zero_mul]
  by_cases h2 : k = 0
  · refine hc₀.mul_ne_zero h1 (by simpa using h1) (h.trans ?_)
    rw [h2, zero_mul, zero_mul]
  -- the largest third coordinates of the two sides differ modulo `8`
  obtain ⟨e, he, hm⟩ := exists_maxC hc₀ h1
  obtain ⟨e', he', hm'⟩ := exists_maxC hk h2
  have hm'' : MaxC (single (HW.z * HW.z) 1) 4 :=
    ⟨(supp_single _ _).mono fun g hg => by subst hg; decide, HW.z * HW.z, by simp, by decide⟩
  have := (hm.mul hm.conj).unique (h ▸ (hm'.mul hm'.conj).mul hm'')
  omega

/-- A nonzero element supported on the subgroup of all `g` with `g.a = 0` or `g.a = 1` has a
multiple that is central, nonzero and supported on the `g` with `g.a = 0`. -/
private theorem exists_norm {c : HWRing} (hc : c ≠ 0) (hs : Supp c (fun g => g.a = 0 ∨ g.a = 1)) :
    ∃ d m : HWRing, c * d = m ∧ d * c = m ∧ m ≠ 0 ∧ (∀ x, m * x = x * m) ∧
      Supp d (fun g => g.a = 0 ∨ g.a = 1) ∧ Supp m (·.a = 0) := by
  let Z : HWRing := single HW.z 1
  have hZ (r : HWRing) : Z * r = cj HW.z r * Z := single_mul_eq HW.z r
  have hZZ : Z * Z = single (HW.z * HW.z) 1 := by simp [Z, single_mul_single]
  -- write `c = c₀ + k * Z` with `c₀` and `k` supported on the `g` with `g.a = 0`
  obtain ⟨c₀, k, hc₀, hk, rfl⟩ : ∃ c₀ k : HWRing, Supp c₀ (·.a = 0) ∧ Supp k (·.a = 0) ∧
      c₀ + k * Z = c := by
    refine ⟨part (·.a = 0) c, (c - part (·.a = 0) c) * single HW.z⁻¹ 1,
      (supp_part _ c).mono fun g hg => hg.1,
      (supp_sub_part _ c).mul (supp_single _ _) fun g l hg hl => ?_, ?_⟩
    · have h1 := (hs g hg.2).resolve_left hg.1
      subst hl
      simp [HW.mul_a, HW.inv_a, HW.z, h1]
    · simp [Z, mul_assoc, single_mul_single, ← one_def]
  have cj2 {r : HWRing} (hr : Supp r (·.a = 0)) : cj HW.z (cj HW.z r) = r := by
    rw [← cj_mul, hr.cj_eq (by decide)]
  have cjZZ : cj HW.z (single (HW.z * HW.z) 1) = single (HW.z * HW.z) 1 := by
    rw [← hZZ, map_mul, show cj HW.z Z = Z by simp [cj, Z]]
  -- the norm `n` of `c`, and its conjugate `w` by `y`
  let n : HWRing := c₀ * cj HW.z c₀ - k * cj HW.z k * single (HW.z * HW.z) 1
  let w : HWRing := cj HW.y n
  have hn : Supp n (·.a = 0) :=
    (hc₀.mul_ker (hc₀.conj HW.z)).sub ((hk.mul_ker (hk.conj HW.z)).mul_ker supp_z_mul_z)
  have hw : Supp w (·.a = 0) := hn.conj HW.y
  have hnw := hn.mul_ker hw
  have hn0 : n ≠ 0 := norm_ne_zero hc₀ hk (by rintro rfl rfl; simp at hc)
  have hzn : cj HW.z n = n := by
    simp only [n, map_sub, map_mul (cj HW.z), cj2 hc₀, cj2 hk, cjZZ]
    rw [(hc₀.conj HW.z).mul_comm hc₀, (hk.conj HW.z).mul_comm hk]
  have hzw : cj HW.z w = w := by
    rw [← cj_mul, hn.cj_congr (q := HW.y * HW.z) (by decide), cj_mul, hzn]
  have hyw : cj HW.y w = n := by rw [← cj_mul, hn.cj_eq (by decide)]
  have e1 : k * Z * cj HW.z c₀ = c₀ * (k * Z) := by
    rw [mul_assoc, hZ, cj2 hc₀, ← mul_assoc, hk.mul_comm hc₀, mul_assoc]
  have e2 : k * Z * (k * Z) = k * cj HW.z k * single (HW.z * HW.z) 1 := by
    rw [mul_assoc, ← mul_assoc Z, hZ, ← hZZ]
    simp only [mul_assoc]
  have e3 : k * Z * c₀ = cj HW.z c₀ * (k * Z) := by
    rw [mul_assoc, hZ, ← mul_assoc, hk.mul_comm (hc₀.conj HW.z), mul_assoc]
  have e4 : k * Z * w = w * (k * Z) := by
    rw [mul_assoc, hZ, hzw, ← mul_assoc, hk.mul_comm hw, mul_assoc]
  have h1 : (c₀ + k * Z) * (cj HW.z c₀ - k * Z) = n := by
    rw [add_mul, mul_sub, mul_sub, e1, e2, sub_add_sub_cancel]
  have h2 : (cj HW.z c₀ - k * Z) * (c₀ + k * Z) = n := by
    rw [sub_mul, mul_add, mul_add, e3, e2, (hc₀.conj HW.z).mul_comm hc₀, add_comm (c₀ * _),
      add_sub_add_left_eq_sub]
  have h3 : w * (c₀ + k * Z) = (c₀ + k * Z) * w := by
    rw [mul_add, add_mul, e4, hw.mul_comm hc₀]
  have h4 (p : HW) : cj p (n * w) = n * w := by
    have h5 : cj HW.y (n * w) = n * w := by rw [map_mul, hyw, hw.mul_comm hn]
    have h6 : cj HW.z (n * w) = n * w := by rw [map_mul, hzn, hzw]
    rcases p.residue_cases with h | h | h | h
    · exact hnw.cj_eq h.1
    · rw [hnw.cj_congr (q := HW.y * HW.z) (by simp [HW.mul_a, HW.inv_a, HW.y, HW.z]; omega),
        cj_mul, h6, h5]
    · rw [hnw.cj_congr (q := HW.y) (by simp [HW.mul_a, HW.inv_a, HW.y]; omega), h5]
    · rw [hnw.cj_congr (q := HW.z) (by simp [HW.mul_a, HW.inv_a, HW.z]; omega), h6]
  refine ⟨(cj HW.z c₀ - k * Z) * w, n * w, by rw [← mul_assoc, h1],
    by rw [mul_assoc, h3, ← mul_assoc, h2], hn.mul_ne_zero hn0 (by simpa [w] using hn0),
    fun x => ?_, ?_, hnw⟩
  · induction x using induction_linear with
    | zero => simp
    | add r v hr hv => rw [mul_add, add_mul, hr, hv]
    | single p a =>
      rw [show (single p a : HWRing) = a • single p 1 by simp, mul_smul_comm, smul_mul_assoc,
        single_mul_eq, h4]
  · refine Supp.mul (S := fun g => g.a = 0 ∨ g.a = 1) (.sub ((hc₀.conj HW.z).mono fun _ => .inl)
      (hk.mul (supp_single HW.z 1) fun g l hg hl => .inr ?_)) hw fun g l hg hl => ?_
    · subst hl
      simp [HW.mul_a, hg, HW.z]
    · rcases hg with hg | hg <;> simp [HW.mul_a, hg, hl]

/-! ### The group ring has no zero divisors -/

/-- Extreme elements of `r` and `v` whose first coordinates add up in absolute value do not cancel
in `r * v`. -/
private theorem top_mul_ne_zero {r v : HWRing} {m n p q : ℤ}
    (hr : Supp r (fun g => -m ≤ g.a ∧ g.a ≤ m)) (hv : Supp v (fun g => -n ≤ g.a ∧ g.a ≤ n))
    (hp : ∃ g, r.coeff g ≠ 0 ∧ g.a = p) (hq : ∃ g, v.coeff g ≠ 0 ∧ g.a = q)
    (h : (p = m ∧ q = n ∧ p % 2 = 0) ∨ (p = -m ∧ q = -n ∧ p % 2 = 0) ∨
      (p = m ∧ q = -n ∧ p % 2 = 1) ∨ (p = -m ∧ q = n ∧ p % 2 = 1)) : r * v ≠ 0 := by
  obtain ⟨g₀, hg₀, hg₀'⟩ := id hp
  obtain ⟨g, k, -, -, h⟩ := exists_coeff_mul_ne_zero g₀ (·.a = p) (·.a = q) hp hq
    (by
      intro g hg
      simp only [HW.mul_a, HW.inv_a]
      split_ifs <;> omega)
    (by
      intro g k g' k' hg hk hg' hk' h'
      have h1 := hr g hg
      have h2 := hv k hk
      have h3 := congrArg HW.a h'
      simp only [HW.mul_a] at h3
      split_ifs at h3 <;> omega)
  rintro h'
  simp [h'] at h

/-- The descent step of `mul_ne_zero_of_lt`: if a product of nonzero elements is zero, then so is
another one with smaller bounds on the first coordinates. -/
private theorem mul_ne_zero_step {r v : HWRing} {N : ℕ} (hr : r ≠ 0) (hv : v ≠ 0) {m n : ℤ}
    (IH : ∀ {m n : ℤ} {r v : HWRing}, 0 ≤ m → 0 ≤ n → m + n < N → r ≠ 0 → v ≠ 0 →
      Supp r (fun g => -m ≤ g.a ∧ g.a ≤ m) → Supp v (fun g => -n ≤ g.a ∧ g.a ≤ n) → r * v ≠ 0)
    (hmn : m + n < N + 1) (hsr : Supp r (fun g => -m ≤ g.a ∧ g.a ≤ m))
    (hsv : Supp v (fun g => -n ≤ g.a ∧ g.a ≤ n))
    (hm : ∃ g, r.coeff g ≠ 0 ∧ (g.a = m ∨ g.a = -m)) (hn : ∃ g, v.coeff g ≠ 0 ∧ g.a = n) :
    r * v ≠ 0 := by
  intro h0
  -- the elements of `r` with `|g.a| = m` lie in one coset, and so do those of `v` with `|g.a| = n`
  let p : ℤ := if m % 2 = 0 then m else -m
  have hp : ∀ g, r.coeff g ≠ 0 → g.a ≠ p := fun g hg hgp =>
    top_mul_ne_zero hsr hsv ⟨g, hg, hgp⟩ hn (by simp only [p, true_and]; split_ifs <;> omega) h0
  obtain ⟨g₀, hg₀, hg₀'⟩ : ∃ g, r.coeff g ≠ 0 ∧ g.a = -p := by
    obtain ⟨g, hg, hg'⟩ := hm
    refine ⟨g, hg, ?_⟩
    have := hp g hg
    simp only [p] at this ⊢
    split_ifs at this ⊢ <;> omega
  have hq : ∀ g, v.coeff g ≠ 0 → g.a ≠ -n := fun g hg hgq =>
    top_mul_ne_zero hsr hsv ⟨g₀, hg₀, hg₀'⟩ ⟨g, hg, hgq⟩
      (by simp only [p, true_and]; split_ifs <;> omega) h0
  have hn0 : 0 ≤ n := by
    obtain ⟨g, hg, hg'⟩ := hn
    have := hsv g hg
    omega
  have hm1 : 1 ≤ m := by
    have h1 := hp g₀ hg₀
    have h2 := hsr g₀ hg₀
    simp only [p] at h1 hg₀'
    split_ifs at h1 hg₀' <;> omega
  -- `single g₁ 1 * c` is the part of `r` on that coset and the next shorter one
  let g₁ : HW := g₀ * HW.z
  have hg₁ : g₁.a = if m % 2 = 0 then 1 - m else m - 1 := by
    simp only [g₁, HW.mul_a, hg₀', HW.z, p]
    split_ifs <;> omega
  let c : HWRing := single g₁⁻¹ 1 * part (fun g => g.a = -p ∨ g.a = g₁.a) r
  have hc : r = single g₁ 1 * c + (r - part (fun g => g.a = -p ∨ g.a = g₁.a) r) := by
    simp [c, ← mul_assoc, single_mul_single, ← one_def]
  have hc0 : c ≠ 0 := by
    intro h
    have := congrArg (fun r : HWRing => r.coeff (g₁⁻¹ * g₀)) h
    simp [c, coeff_part_pos (S := fun g => g.a = -p ∨ g.a = g₁.a) (.inl hg₀'), hg₀] at this
  have hsc : Supp c (fun g => g.a = 0 ∨ g.a = 1) := by
    refine (supp_single _ _).mul (supp_part _ r) fun g k hg hk => ?_
    subst hg
    have := hk.1
    rw [hg₁] at this
    simp only [HW.mul_a, HW.inv_a, hg₁]
    simp only [p] at this
    split_ifs at this ⊢ <;> omega
  obtain ⟨d, M, h1, h2, hM, hMc, hd, hsM⟩ := exists_norm hc0 hsc
  have hMne {x : HWRing} (hx : x ≠ 0) : M * x ≠ 0 :=
    mul_ne_zero_of_supp (hsM.mono fun g hg => by omega) hM hx
  -- `r * d` is shorter than `r`, and `c * v` is no longer than `v`
  refine IH (m := m - 1) (n := n) (r := r * d) (v := c * v) (by omega) hn0 (by omega)
    (fun h => hMne hr ?_) (fun h => hMne hv ?_) ?_ ?_ ?_
  · rw [hMc, ← h2, ← mul_assoc, h, zero_mul]
  · rw [← h2, mul_assoc, h, mul_zero]
  · rw [hc, add_mul, mul_assoc, h1]
    refine ((supp_single _ _).mul hsM fun g k hg hk => ?_).add
      ((supp_sub_part _ r).mul hd fun g k hg hk => ?_)
    · subst hg
      simp only [HW.mul_a, hk, hg₁]
      split_ifs <;> omega
    · have h3 := hsr g hg.2
      have h4 := hp g hg.2
      have h5 := hg.1
      rw [hg₁] at h5
      simp only [HW.mul_a]
      simp only [p] at h4 h5
      split_ifs at h4 h5 ⊢ <;> omega
  · refine hsc.mul (S' := fun g => v.coeff g ≠ 0) (fun g hg => hg) fun g k hg hk => ?_
    have h3 := hsv k hk
    have h4 := hq k hk
    simp only [HW.mul_a]
    split_ifs <;> omega
  · rw [mul_assoc, ← mul_assoc d, h2, ← mul_assoc, ← hMc, mul_assoc, h0, mul_zero]

private theorem mul_ne_zero_of_lt (N : ℕ) : ∀ {m n : ℤ} {r v : HWRing}, 0 ≤ m → 0 ≤ n →
    m + n < N → r ≠ 0 → v ≠ 0 → Supp r (fun g => -m ≤ g.a ∧ g.a ≤ m) →
    Supp v (fun g => -n ≤ g.a ∧ g.a ≤ n) → r * v ≠ 0 := by
  induction N with
  | zero => intros; omega
  | succ N IH =>
    intro m n r v hm hn hmn hr hv hsr hsv
    push_cast at hmn
    by_cases h1 : ∃ g, r.coeff g ≠ 0 ∧ (g.a = m ∨ g.a = -m)
    · by_cases h2 : ∃ g, v.coeff g ≠ 0 ∧ (g.a = n ∨ g.a = -n)
      · obtain ⟨g, hg, hg' | hg'⟩ := h2
        · exact mul_ne_zero_step hr hv IH hmn hsr hsv h1 ⟨g, hg, hg'⟩
        · -- apply `swap`
          let e : HWRing ≃ₐ[ℤ] HWRing := domCongr ℤ ℤ HW.swap
          have he {r : HWRing} {m : ℤ} (hsr : Supp r (fun g => -m ≤ g.a ∧ g.a ≤ m)) :
              Supp (e r) (fun g => -m ≤ g.a ∧ g.a ≤ m) := by
            intro g hg
            have h3 := hsr (HW.swap.symm g) (by simpa [e] using hg)
            have h4 := HW.swap_a (HW.swap.symm g)
            rw [MulEquiv.apply_symm_apply] at h4
            omega
          have h3 := mul_ne_zero_step (r := e r) (v := e v) (by simpa using hr) (by simpa using hv)
            IH hmn (he hsr) (he hsv)
            (by
              obtain ⟨g, hg, hg'⟩ := h1
              exact ⟨HW.swap g, by simpa [e] using hg, by rw [HW.swap_a]; omega⟩)
            ⟨HW.swap g, by simpa [e] using hg, by rw [HW.swap_a]; omega⟩
          rw [← map_mul] at h3
          exact fun h => h3 (by rw [h, map_zero])
      · have h3 : ∀ g, v.coeff g ≠ 0 → g.a ≠ n ∧ g.a ≠ -n := by simpa using h2
        have h4 : Supp v (fun g => -(n - 1) ≤ g.a ∧ g.a ≤ n - 1) := fun g hg => by
          have := h3 g hg
          have := hsv g hg
          omega
        obtain ⟨g, hg⟩ := exists_coeff_ne_zero hv
        have := h4 g hg
        exact IH hm (by omega) (by omega) hr hv hsr h4
    · have h3 : ∀ g, r.coeff g ≠ 0 → g.a ≠ m ∧ g.a ≠ -m := by simpa using h1
      have h4 : Supp r (fun g => -(m - 1) ≤ g.a ∧ g.a ≤ m - 1) := fun g hg => by
        have := h3 g hg
        have := hsr g hg
        omega
      obtain ⟨g, hg⟩ := exists_coeff_ne_zero hr
      have := h4 g hg
      exact IH (by omega) hn (by omega) hr hv h4 hsv

private theorem exists_bound (r : HWRing) : ∃ m : ℕ, Supp r (fun g => -m ≤ g.a ∧ g.a ≤ m) := by
  refine ⟨r.coeff.support.sup fun g => g.a.natAbs, fun g hg => ?_⟩
  have := Finset.le_sup (f := fun g : HW => g.a.natAbs) (Finsupp.mem_support_iff.mpr hg)
  omega

private instance instNoZeroDivisorsHWRing : NoZeroDivisors HWRing where
  eq_zero_or_eq_zero_of_mul_eq_zero {r v} h := by
    by_contra! h'
    obtain ⟨m, hm⟩ := exists_bound r
    obtain ⟨n, hn⟩ := exists_bound v
    exact mul_ne_zero_of_lt (m + n + 1) (by omega) (by omega) (by push_cast; omega) h'.1 h'.2
      hm hn h

/-! ### The group ring has no invariant order -/

private theorem sub_mem_of_rel {C : Set HWRing} (hadd : ∀ r ∈ C, ∀ v ∈ C, r + v ∈ C) {a b : HW}
    (hab : a * a * b * (a * a) = b) (ha : ∀ r ∈ C, single a 1 * r ∈ C)
    (hb : ∀ r ∈ C, single b 1 * r ∈ C) (ha1 : single a 1 - 1 ∈ C) (hb1 : single b 1 - 1 ∈ C) :
    (single b 1 - single a 1 : HWRing) ∈ C := by
  have h1 : (single (a * a) 1 - 1 : HWRing) ∈ C := by
    have := hadd _ (ha _ ha1) _ ha1
    rwa [mul_sub, single_mul_single, mul_one, mul_one, sub_add_sub_cancel] at this
  have := hadd _ (hadd _ (ha _ (ha _ (hb _ h1))) _ (ha _ (ha _ hb1))) _ (ha _ ha1)
  simp only [mul_sub, single_mul_single, mul_one, ← mul_assoc] at this
  rw [mul_assoc (a * a * b) a a, hab] at this
  convert this using 1
  abel

private theorem exists_sign {C : Set HWRing} (htot : ∀ r, r ∈ C ∨ -r ∈ C) {S : Subgroup HW}
    (hinv : ∀ p ∈ S, ∀ r ∈ C, single p 1 * r ∈ C) {p : HW} (hp : p ∈ S) :
    ∃ q ∈ S, (q = p ∨ q = p⁻¹) ∧ (single q 1 - 1 : HWRing) ∈ C := by
  rcases htot (single p 1 - 1) with h | h
  · exact ⟨p, hp, .inl rfl, h⟩
  · refine ⟨p⁻¹, S.inv_mem hp, .inr rfl, ?_⟩
    have := hinv _ (S.inv_mem hp) _ h
    simpa [mul_sub, one_def] using this

/-- The additive group of the group ring has no positive cone that is stable under left
multiplication by `x` and `y`. -/
private theorem not_exists_cone (C : Set HWRing) (hadd : ∀ r ∈ C, ∀ v ∈ C, r + v ∈ C)
    (hanti : ∀ r ∈ C, -r ∈ C → r = 0) (htot : ∀ r, r ∈ C ∨ -r ∈ C) {S : Subgroup HW}
    (hx : HW.x ∈ S) (hy : HW.y ∈ S) (hinv : ∀ p ∈ S, ∀ r ∈ C, single p 1 * r ∈ C) : False := by
  obtain ⟨a, haS, ha, ha1⟩ := exists_sign htot hinv hx
  obtain ⟨b, hbS, hb, hb1⟩ := exists_sign htot hinv hy
  have h1 : a * a * b * (a * a) = b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ext <;> decide
  have h2 : b * b * a * (b * b) = a := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ext <;> decide
  have h3 := sub_mem_of_rel hadd h1 (hinv a haS) (hinv b hbS) ha1 hb1
  have h4 := sub_mem_of_rel hadd h2 (hinv b hbS) (hinv a haS) hb1 ha1
  have h5 : b = a := by
    have := congrArg (fun r : HWRing => r.coeff b) (hanti _ h3 (by simpa using h4))
    by_contra hne
    simp [Ne.symm hne] at this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    exact absurd (congrArg HW.a h5) (by decide)

/-! ### The counterexample -/

/-- The free group on two generators. -/
private abbrev Free := Monoid.CoprodI fun _ : Bool => Multiplicative ℤ

open GeneralizedTorsionFreeProductKourovka16Problem49Wanted in
private theorem eq_one_of_mul_prod_eq_one (w : Free) (gs : List Free)
    (h : w * (gs.map fun g => g⁻¹ * w * g).prod = 1) : w = 1 := by
  by_contra hw
  refine freeProductNoGeneralizedTorsion_holds Bool (fun _ => Multiplicative ℤ) ?_ w
    ⟨hw, 1 :: gs, by simp, by simpa using h⟩
  rintro - g ⟨hg, l, hl, hl'⟩
  have h1 : g ^ l.length = 1 := by
    rw [← hl']
    simp [mul_comm]
  have h2 : l.length • Multiplicative.toAdd g = 0 := by rw [← toAdd_pow, h1, toAdd_one]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact hl (List.length_eq_zero_iff.mp h3)
  · exact hg (by simpa using h3)

/-- The homomorphism that sends the two generators to `x` and `y`. -/
private def toHW : Free →* HW := Monoid.CoprodI.lift fun i => zpowersHom HW (cond i HW.x HW.y)

private theorem x_mem_range : HW.x ∈ toHW.range :=
  ⟨Monoid.CoprodI.of (i := true) (Multiplicative.ofAdd 1), by simp [toHW]⟩

private theorem y_mem_range : HW.y ∈ toHW.range :=
  ⟨Monoid.CoprodI.of (i := false) (Multiplicative.ofAdd 1), by simp [toHW]⟩

/-- The action of the free group on the group ring, by left multiplication through `toHW`. -/
private def act : Free →* MulAut (Multiplicative HWRing) :=
  ((MulAutMultiplicative HWRing).symm.toMonoidHom.comp
    (AddAut.mulLeft.comp (MonoidAlgebra.of ℤ HW).toHomUnits)).comp toHW

private theorem act_apply (w : Free) (r : HWRing) :
    act w (Multiplicative.ofAdd r) = Multiplicative.ofAdd (single (toHW w) 1 * r) := rfl

/-- The group of the counterexample. -/
private abbrev Ex := Multiplicative HWRing ⋊[act] Free

open SemidirectProduct Multiplicative

private theorem conj_inl (g : Ex) (r : HWRing) :
    g * inl (ofAdd r) * g⁻¹ = inl (ofAdd (single (toHW g.right) 1 * r)) := by
  ext
  · simp [← act_apply, mul_comm]
  · simp

private theorem prod_conj_inl (r : HWRing) (gs : List Ex) :
    ∃ s : HWRing, MonoidAlgebra.lift ℤ ℤ HW 1 s = gs.length ∧
      (gs.map fun g => g⁻¹ * inl (ofAdd r) * g).prod = (inl (ofAdd (s * r)) : Ex) := by
  induction gs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons g gs ih =>
    obtain ⟨s, hs, hs'⟩ := ih
    have h := conj_inl g⁻¹ r
    rw [inv_inv] at h
    refine ⟨single (toHW g⁻¹.right) 1 + s, by simp [← hs, add_comm], ?_⟩
    rw [List.map_cons, List.prod_cons, hs', h, ← map_mul, ← ofAdd_add, add_mul]

private theorem mem_range_inl (g : Ex) (gs : List Ex)
    (h : g * (gs.map fun k => k⁻¹ * g * k).prod ∈ (inl : Multiplicative HWRing →* Ex).range) :
    g ∈ (inl : Multiplicative HWRing →* Ex).range := by
  rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker] at h ⊢
  refine eq_one_of_mul_prod_eq_one _ (gs.map rightHom) ?_
  rw [map_mul, map_list_prod, List.map_map] at h
  simpa only [List.map_map, Function.comp_def, map_mul, map_inv] using h

private theorem isSGroup_ex : IsSGroup Ex := by
  intro g gs h
  rw [Subgroup.mem_bot] at h
  suffices hg : g = 1 by simp [hg]
  obtain ⟨r, rfl⟩ := mem_range_inl g gs (by rw [h]; exact one_mem _)
  obtain ⟨r, rfl⟩ := ofAdd.surjective r
  obtain ⟨s, hs, hs'⟩ := prod_conj_inl r gs
  rw [hs', ← map_mul, ← ofAdd_add, ← one_add_mul] at h
  have h1 : (1 + s) * r = 0 := ofAdd_eq_one.mp (inl_injective (h.trans (map_one inl).symm))
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have := congrArg (MonoidAlgebra.lift ℤ ℤ HW 1) h2
    simp only [map_add, map_one, hs, map_zero] at this
    omega
  · simp [h2]

end

/-- **Strictly isolated abelian normal subgroups without invariant orders.** Some $S$-group $G$ has
a strictly isolated abelian normal subgroup $A$ on which no linear order is both compatible with
multiplication and preserved by conjugation by every element of $G$. This answers Kourovka
Problem 1.49 in the negative.

A subgroup $H$ of $G$ is strictly isolated when a product $x \cdot x^{g_1} \cdots x^{g_n}$ of an
element $x \in G$ and finitely many of its conjugates $x^g = g^{-1} x g$ can only lie in $H$ if all
of its factors do, and $G$ is an $S$-group when its trivial subgroup is strictly isolated.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.49 (A. I. Kokorin) (not read;
unverified); resolution: V. V. Bludov, Algebra and Logic 11 (1972), 341-349. -/
public theorem strictlyIsolatedAbelianNormalHasInvariantOrder_refuted :
    ¬ strictlyIsolatedAbelianNormalHasInvariantOrder := by
  open SemidirectProduct Multiplicative in
  intro H
  obtain ⟨C, -, hmul, hanti, htot, hinv⟩ := H Ex (inl : Multiplicative HWRing →* Ex).range
    isSGroup_ex (by rw [range_inl_eq_ker_rightHom]; infer_instance)
    (by rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩; rw [← map_mul, ← map_mul, mul_comm])
    (by
      intro g gs h
      have hg := mem_range_inl g gs h
      refine ⟨hg, fun k _ => ?_⟩
      rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker] at hg ⊢
      rw [map_mul, map_mul, hg, mul_one, map_inv, inv_mul_cancel])
  refine not_exists_cone {r | (inl (ofAdd r) : Ex) ∈ C} ?_ ?_ ?_ x_mem_range y_mem_range ?_
  · intro r hr v hv
    have := hmul _ hr _ hv
    rwa [← map_mul, ← ofAdd_add] at this
  · intro r hr hr'
    have := hanti _ hr (by simpa using hr')
    exact ofAdd_eq_one.mp (inl_injective (this.trans (map_one inl).symm))
  · intro r
    simpa using htot (inl (ofAdd r)) ⟨_, rfl⟩
  · rintro _ ⟨w, rfl⟩ r hr
    have := hinv (inr w) _ hr
    rwa [conj_inl, right_inr] at this

end MathlibExt.GroupTheory.StrictlyIsolatedAbelianInvariantOrderKourovka1Problem49Wanted
