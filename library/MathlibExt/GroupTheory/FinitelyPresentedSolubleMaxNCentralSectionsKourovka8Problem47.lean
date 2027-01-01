/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# A finitely presented soluble group without max-n (Kourovka Problem 8.47)

The construction here uses upper triangular matrices of size four. We work with a finite
presentation, not with a presumed presentation theorem for the matrix group. The three simple
root generators are `x`, `y`, `z`, the next two are `d`, `e`. Two diagonal generators `t`, `u`
give sixth roots, with weights `(1,0)`, `(-1,1)`, `(0,-1)`, `(0,1)`, `(-1,0)` respectively.
Every pair of independent weights can be shifted to arbitrary integral levels. The two remaining
commutators, in the top right corner, agree by collecting the product `x * y * z` in two ways.

The three extra diagonal generators double successive rows while fixing the rows below them.
This makes every central element of *every* quotient come from the diagonal subgroup. On the
other hand, in a rational affine action, conjugation scales the corner only by powers of two.
Allowing successively larger powers of three in its denominator gives the normal chain.

Problem statement adapted from UnsolvedMath, ulamai/UnsolvedMath v1.8.0, record UM-00700497
(`KOU-8.47`), CC BY 4.0.

## References

* *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 8.47
  (not read; unverified).
* [Yu. V. Sosnovskii, *Finitely presented solvable groups that do not satisfy the maximal
  condition for normal subgroups* (pp. 577–580) (not read; unverified)][sosnovskii1984solvable].
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FinitelyPresentedSolubleMaxNCentralSectionsKourovka8Problem47Wanted

/-- **Kourovka Problem 8.47 (finitely presented soluble groups without max-n).**
The proposition that there is a finitely presented soluble group $G$ with an infinite strictly
ascending chain of normal subgroups but with every central section finitely generated. Here a
central section is $H/K$ for $K$ normal in $G$, $K \le H$ and $[H,G] \le K$.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 8.47
(not read; unverified). -/
def finitelyPresentedSolubleCentralSectionsFG : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧
    ¬ WellFoundedGT {N : Subgroup G // N.Normal} ∧
    ∀ (H K : Subgroup G) [K.Normal], K ≤ H → (∀ h ∈ H, ∀ g : G, h * g * h⁻¹ * g⁻¹ ∈ K) →
      Group.FG (H ⧸ K.subgroupOf H)

open Subgroup
open scoped commutatorElement Pointwise

variable {G : Type*} [Group G]

/-! ### Presentation -/

private def equations (f : Fin 10 → G) : Fin 43 → G × G :=
  let t := f 0
  let u := f 1
  let r := f 2
  let s := f 3
  let v := f 4
  let x := f 5
  let y := f 6
  let z := f 7
  let d := f 8
  let e := f 9
  ![(t * u, u * t), (t * r, r * t), (t * s, s * t), (t * v, v * t),
    (u * r, r * u), (u * s, s * u), (u * v, v * u),
    (r * s, s * r), (r * v, v * r), (s * v, v * s),
    (t * x, x ^ 6 * t), (u * x, x * u), (t * u * y, y * (t * u)), (u * y, y ^ 6 * u),
    (t * z, z * t), (u * z ^ 6, z * u), (t * d, d * t), (u * d, d ^ 6 * u),
    (t * e ^ 6, e * t), (u * e, e * u),
    (r * x, x ^ 2 * r), (r * y, y * r), (r * z, z * r), (r * d, d ^ 2 * r), (r * e, e * r),
    (s * x, x * s), (s * y, y ^ 2 * s), (s * z, z * s), (s * d, d ^ 2 * s), (s * e, e ^ 2 * s),
    (v * x, x * v), (v * y, y * v), (v * z, z ^ 2 * v), (v * d, d * v), (v * e, e ^ 2 * v),
    (x * y, d * (y * x)), (y * z, e * (z * y)), (x * z, z * x), (x * d, d * x),
    (y * d, d * y), (y * e, e * y), (z * e, e * z), (d * e, e * d)]

private abbrev words := equations (FreeGroup.of : Fin 10 → FreeGroup (Fin 10))
private def relators : Set (FreeGroup (Fin 10)) := Set.range fun i => (words i).1 * (words i).2⁻¹
private abbrev P := PresentedGroup relators
private abbrev gen (i : Fin 10) : P := PresentedGroup.of i

private lemma eval_eqns (φ : FreeGroup (Fin 10) →* G) (i : Fin 43) :
    Prod.map φ φ (words i) = equations (fun j => φ (FreeGroup.of j)) i := by
  fin_cases i <;> simp [words, equations]

private lemma rel (i : Fin 43) : (equations gen i).1 = (equations gen i).2 := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators) (Set.mem_range_self i)
  have he := eval_eqns (PresentedGroup.mk relators) i
  exact (congrArg Prod.fst he).symm.trans (h.trans (congrArg Prod.snd he))

private abbrev t := gen 0
private abbrev u := gen 1
private abbrev r := gen 2
private abbrev s := gen 3
private abbrev v := gen 4
private abbrev x := gen 5
private abbrev y := gen 6
private abbrev z := gen 7
private abbrev d := gen 8
private abbrev e := gen 9

private lemma tu : Commute t u := rel 0
private lemma ty : Commute (t * u) y := rel 12

private def diagSet : Set P := {t, u, r, s, v}
private abbrev T := closure diagSet

private lemma diag_comm : IsMulCommutative T := by
  apply isMulCommutative_closure
  have h₁ : Commute t r := rel 1
  have h₂ : Commute t s := rel 2
  have h₃ : Commute t v := rel 3
  have h₄ : Commute u r := rel 4
  have h₅ : Commute u s := rel 5
  have h₆ : Commute u v := rel 6
  have h₇ : Commute r s := rel 7
  have h₈ : Commute r v := rel 8
  have h₉ : Commute s v := rel 9
  have h₀ := tu
  intro a ha b hb _
  simp only [diagSet, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | exact Commute.refl _ | assumption | exact Commute.symm (by assumption)

/-! ### The five root subgroups -/

private def level (a b : G) (i : ℤ) := MulAut.conj (a ^ i) b

private lemma level_zero (a b : G) : level a b 0 = b := by simp [level]

private lemma conj_level {a b c : G} (h : Commute a b) (i : ℤ) :
    MulAut.conj a (level b c i) = level b (MulAut.conj a c) i := by
  exact DFunLike.congr_fun ((h.zpow_right i).map MulAut.conj).eq c

private lemma level_add (a b : G) (i j : ℤ) :
    level a b (i + j) = MulAut.conj (a ^ i) (level a b j) := by
  simp only [level, zpow_add, map_mul, MulAut.mul_apply]

private lemma raise_six {a b : G} (h : a * b = b ^ 6 * a) (i : ℤ) :
    level a b (i + 1) = level a b i ^ 6 := by
  rw [level_add, level, zpow_one, show MulAut.conj a b = b ^ 6 from mul_inv_eq_iff_eq_mul.mpr h,
    map_pow]
  rfl

private lemma lower_six {a b : G} (h : a * b ^ 6 = b * a) (i : ℤ) :
    level a b i = level a b (i + 1) ^ 6 := by
  rw [level_add, show level a b 1 = MulAut.conj a b by simp [level], ← map_pow, ← map_pow,
    show MulAut.conj a (b ^ 6) = b from mul_inv_eq_iff_eq_mul.mpr h]
  rfl

private lemma chain_comm {f : ℤ → G} (hf : ∀ i, f (i + 1) = f i ^ 6) (i j : ℤ) :
    Commute (f i) (f j) := by
  have aux (k : ℤ) (n : ℕ) : Commute (f k) (f (k + n)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, hf]; exact ih.pow_right 6
  rcases le_total i j with h | h
  · simpa [Int.toNat_of_nonneg (sub_nonneg.mpr h)] using aux i (j - i).toNat
  · simpa [Int.toNat_of_nonneg (sub_nonneg.mpr h)] using (aux j (i - j).toNat).symm

private lemma rev_chain_comm {f : ℤ → G} (hf : ∀ i, f i = f (i + 1) ^ 6) (i j : ℤ) :
    Commute (f i) (f j) := by
  have h (k : ℤ) : f (-(k + 1)) = f (-k) ^ 6 := by
    simpa only [show -(k + 1) + 1 = -k by omega] using hf (-(k + 1))
  simpa using chain_comm (f := fun k => f (-k)) h (-i) (-j)

private abbrev X := level t x
private abbrev Y := level u y
private abbrev Z := level u z
private abbrev D := level u d
private abbrev E := level t e

private lemma XX (i j : ℤ) : Commute (X i) (X j) :=
  chain_comm (f := X) (raise_six (show t * x = x ^ 6 * t from rel 10)) i j
private lemma YY (i j : ℤ) : Commute (Y i) (Y j) :=
  chain_comm (f := Y) (raise_six (show u * y = y ^ 6 * u from rel 13)) i j
private lemma ZZ (i j : ℤ) : Commute (Z i) (Z j) :=
  rev_chain_comm (f := Z) (lower_six (show u * z ^ 6 = z * u from rel 15)) i j
private lemma DD (i j : ℤ) : Commute (D i) (D j) :=
  chain_comm (f := D) (raise_six (show u * d = d ^ 6 * u from rel 17)) i j
private lemma EE (i j : ℤ) : Commute (E i) (E j) :=
  rev_chain_comm (f := E) (lower_six (show t * e ^ 6 = e * t from rel 18)) i j

private lemma fixed {a b : G} (h : Commute a b) : MulAut.conj a b = b :=
  mul_inv_eq_iff_eq_mul.mpr h.eq

private lemma bracket {a b c : G} (h : a * b = c * (b * a)) : ⁅a, b⁆ = c := by
  rw [commutatorElement_def, h]
  group

-- Only the two independent weights are needed to transport a relation between root groups.
private def move (i j : ℤ) := MulAut.conj (t ^ i * u ^ j)

private lemma moveX (i j : ℤ) : move i j x = X i := by
  rw [move, map_mul, MulAut.mul_apply, fixed ((show Commute u x from rel 11).zpow_left j)]
  rfl

private lemma moveY (i j : ℤ) : move i j y = Y (j - i) := by
  have h : t ^ i * u ^ j = u ^ (j - i) * (t * u) ^ i := by
    rw [tu.mul_zpow, ← mul_assoc, ((tu.zpow_left i).zpow_right (j - i)).symm.eq, mul_assoc,
      ← zpow_add, sub_add_cancel]
  rw [move, h, map_mul, MulAut.mul_apply, fixed (ty.zpow_left i)]
  rfl

private lemma moveZ (i j : ℤ) : move i j z = Z j := by
  rw [move, ((tu.zpow_left i).zpow_right j).eq, map_mul, MulAut.mul_apply,
    fixed ((show Commute t z from rel 14).zpow_left i)]
  rfl

private lemma moveD (i j : ℤ) : move i j d = D j := by
  rw [move, ((tu.zpow_left i).zpow_right j).eq, map_mul, MulAut.mul_apply,
    fixed ((show Commute t d from rel 16).zpow_left i)]
  rfl

private lemma moveE (i j : ℤ) : move i j e = E i := by
  rw [move, map_mul, MulAut.mul_apply, fixed ((show Commute u e from rel 19).zpow_left j)]
  rfl

private lemma XY (i j : ℤ) : ⁅X i, Y j⁆ = D (j + i) := by
  have h := congrArg (move i (j + i)) (bracket (show x * y = d * (y * x) from rel 35))
  rwa [map_commutatorElement, moveX, moveY, moveD, add_sub_cancel_right] at h

private lemma YZ (i j : ℤ) : ⁅Y i, Z j⁆ = E (j - i) := by
  have h := congrArg (move (j - i) j) (bracket (show y * z = e * (z * y) from rel 36))
  rwa [map_commutatorElement, moveY, moveZ, moveE, sub_sub_cancel] at h

private lemma XZ (i j : ℤ) : Commute (X i) (Z j) := by
  simpa only [moveX, moveZ] using (show Commute x z from rel 37).map (move i j)

private lemma XD (i j : ℤ) : Commute (X i) (D j) := by
  simpa only [moveX, moveD] using (show Commute x d from rel 38).map (move i j)

private lemma YD (i j : ℤ) : Commute (Y i) (D j) := by
  simpa only [moveY, moveD, sub_sub_cancel] using
    (show Commute y d from rel 39).map (move (j - i) j)

private lemma YE (i j : ℤ) : Commute (Y i) (E j) := by
  simpa only [moveY, moveE, add_sub_cancel_right] using
    (show Commute y e from rel 40).map (move j (i + j))

private lemma ZE (i j : ℤ) : Commute (Z i) (E j) := by
  simpa only [moveZ, moveE] using (show Commute z e from rel 41).map (move j i)

private lemma DE (i j : ℤ) : Commute (D i) (E j) := by
  simpa only [moveD, moveE] using (show Commute d e from rel 42).map (move j i)

/-! ### The corner -/

private lemma comm_bracket {a b c : G} (hab : Commute a b) (hac : Commute a c) :
    Commute a ⁅b, c⁆ :=
  ((hab.mul_right hac).mul_right hab.inv_right).mul_right hac.inv_right

private lemma conj_by_bracket {a b c : G} (h : ⁅a, b⁆ = c) : MulAut.conj a b = c * b := by
  rw [← h, commutatorElement_def, MulAut.conj_apply, inv_mul_cancel_right]

private def W (i j : ℤ) := ⁅X i, E j⁆

private lemma corner (i j : ℤ) : W i j = ⁅D i, Z j⁆ := by
  have hxy : ⁅X i, Y 0⁆ = D i := by simpa using XY i 0
  have hyz : ⁅Y 0, Z j⁆ = E j := by simpa using YZ 0 j
  have h : MulAut.conj (X i) (E j) = ⁅D i, Z j⁆ * E j := by
    calc
      _ = ⁅D i * Y 0, Z j⁆ := by
        rw [← hyz, map_commutatorElement, conj_by_bracket hxy, fixed (XZ i j)]
      _ = D i * (Y 0 * Z j * (Y 0)⁻¹) * (D i)⁻¹ * (Z j)⁻¹ := by
        rw [commutatorElement_def]; group
      _ = D i * (E j * Z j) * (D i)⁻¹ * (Z j)⁻¹ := by
        rw [← MulAut.conj_apply (Y 0) (Z j), conj_by_bracket hyz]
      _ = E j * ⁅D i, Z j⁆ := by rw [← mul_assoc, (DE i j).eq, commutatorElement_def]; group
      _ = _ := (comm_bracket (DE i j).symm (ZE j j).symm).eq
  rw [W, commutatorElement_def, ← MulAut.conj_apply, h, mul_inv_cancel_right]

private lemma XW (k i j : ℤ) : Commute (X k) (W i j) := by
  rw [corner]; exact comm_bracket (XD k i) (XZ k j)

private lemma DW (k i j : ℤ) : Commute (D k) (W i j) :=
  comm_bracket (XD i k).symm (DE k j)

private lemma EW (k i j : ℤ) : Commute (E k) (W i j) := by
  rw [corner]; exact comm_bracket (DE i k).symm (ZE j k).symm

private lemma ZW (k i j : ℤ) : Commute (Z k) (W i j) :=
  comm_bracket (XZ i k).symm (ZE k j)

private lemma YW (k i j : ℤ) : Commute (Y k) (W i j) := by
  have hyx : ⁅Y k, X i⁆ = (D (k + i))⁻¹ := by rw [← XY, commutatorElement_inv]
  have h : MulAut.conj (Y k) (W i j) = W i j := by
    rw [W, map_commutatorElement, conj_by_bracket hyx, fixed (YE k j),
      (XD i (k + i)).inv_right.symm.eq, commutatorElement_def, mul_inv_rev, inv_inv,
      mul_assoc (X i), (DE (k + i) j).inv_left.eq, commutatorElement_def]
    group
  exact mul_inv_eq_iff_eq_mul.mp h

private lemma WW (i j k l : ℤ) : Commute (W i j) (W k l) :=
  comm_bracket (XW k i j).symm (EW l i j).symm

/-! ### Three abelian rows -/

private def firstRow := Set.range X ∪ Set.range D ∪ Set.range (Function.uncurry W)
private def secondRow := Set.range Y ∪ Set.range E
private abbrev A := closure firstRow
private abbrev B := closure secondRow
private abbrev C := closure (Set.range Z)
private abbrev U := A ⊔ (B ⊔ C)

private lemma first_comm : IsMulCommutative A := by
  apply isMulCommutative_closure
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) _
    ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨⟨k, l⟩, rfl⟩) _
  · exact XX i k
  · exact XD i k
  · exact XW i k l
  · exact (XD k i).symm
  · exact DD i k
  · exact DW i k l
  · exact (XW k i j).symm
  · exact (DW k i j).symm
  · exact WW i j k l

private lemma second_comm : IsMulCommutative B := by
  apply isMulCommutative_closure
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩) _
  · exact YY i j
  · exact YE i j
  · exact (YE j i).symm
  · exact EE i j

private lemma third_comm : IsMulCommutative C := by
  apply isMulCommutative_closure
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact ZZ i j

private lemma normalizes {g : G} {S : Set G}
    (h : ∀ a ∈ S, MulAut.conj g a ∈ closure S ∧ MulAut.conj g⁻¹ a ∈ closure S) :
    g ∈ normalizer (closure S) := by
  have h₁ : closure S ≤ (closure S).comap (MulAut.conj g).toMonoidHom :=
    (closure_le _).mpr fun a ha => (h a ha).1
  have h₂ : closure S ≤ (closure S).comap (MulAut.conj g⁻¹).toMonoidHom :=
    (closure_le _).mpr fun a ha => (h a ha).2
  apply mem_normalizer_iff.mpr
  exact fun a => ⟨fun ha => h₁ ha, fun ha => by
    have : MulAut.conj g⁻¹ (g * a * g⁻¹) ∈ closure S := h₂ ha
    simpa [MulAut.conj_apply, mul_assoc] using this⟩

private lemma normalizes_of_bracket {g : G} {S : Set G}
    (h : ∀ a ∈ S, ⁅a, g⁆ ∈ closure S ∧ Commute g ⁅a, g⁆) : g ∈ normalizer (closure S) := by
  apply normalizes
  intro a ha
  obtain ⟨hc, hg⟩ := h a ha
  have h₁ : MulAut.conj g a = ⁅a, g⁆⁻¹ * a := conj_by_bracket (commutatorElement_inv a g).symm
  have h₂ : MulAut.conj g⁻¹ a = ⁅a, g⁆ * a := by
    apply (MulAut.conj g).injective
    rw [map_mul, fixed hg, h₁, mul_inv_cancel_left]
    simp [MulAut.conj_apply, mul_assoc]
  rw [h₁, h₂]
  exact ⟨mul_mem (inv_mem hc) (subset_closure ha), mul_mem hc (subset_closure ha)⟩

private lemma trivial_bracket {a g : G} (H : Subgroup G) (h : Commute a g) :
    ⁅a, g⁆ ∈ H ∧ Commute g ⁅a, g⁆ := by
  rw [commutatorElement_eq_one_iff_commute.mpr h]
  exact ⟨one_mem H, Commute.one_right _⟩

private lemma corner_mem (i j : ℤ) : W i j ∈ A := subset_closure (.inr ⟨(i, j), rfl⟩)

private lemma first_normal : B ⊔ C ≤ normalizer A := by
  apply sup_le <;> apply (closure_le _).mpr
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> apply normalizes_of_bracket <;>
      rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · rw [XY]; exact ⟨subset_closure (.inl (.inr (Set.mem_range_self _))), YD _ _⟩
    · exact trivial_bracket A (YD i j).symm
    · exact trivial_bracket A (YW i j k).symm
    · exact ⟨corner_mem j i, EW i j i⟩
    · exact trivial_bracket A (DE j i)
    · exact trivial_bracket A (EW i j k).symm
  · rintro _ ⟨i, rfl⟩
    apply normalizes_of_bracket
    rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact trivial_bracket A (XZ j i)
    · rw [← corner]; exact ⟨corner_mem j i, ZW i j i⟩
    · exact trivial_bracket A (ZW i j k).symm

private lemma second_normal : C ≤ normalizer B := by
  apply (closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  apply normalizes_of_bracket
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · rw [YZ]; exact ⟨subset_closure (.inr (Set.mem_range_self _)), ZE _ _⟩
  · exact trivial_bracket B (ZE i j).symm

private lemma split_sup {H J : Subgroup G} (hn : J ≤ normalizer H) {g : G} (hg : g ∈ H ⊔ J) :
    ∃ a ∈ H, ∃ b ∈ J, a * b = g := by
  change g ∈ ((H ⊔ J : Subgroup G) : Set G) at hg
  rw [coe_mul_of_right_le_normalizer_left _ _ hn] at hg
  exact hg

private lemma solvable_sup {H J : Subgroup G} (hn : J ≤ normalizer H)
    (hH : Group.IsSolvable H) (hJ : Group.IsSolvable J) :
    Group.IsSolvable (H ⊔ J : Subgroup G) := by
  let L := H ⊔ J
  let N := H.subgroupOf L
  have hN : N.Normal := normal_subgroupOf_of_le_normalizer (sup_le H.le_normalizer hn)
  let ι := subgroupOfEquivOfLe (show H ≤ L from le_sup_left)
  have h₁ : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
    (f := ι.toMonoidHom) ι.injective
  let q := QuotientGroup.mk' N
  let f := q.comp (Subgroup.inclusion (show J ≤ L from le_sup_right))
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨a, ha, b, hb, rfl⟩ := split_sup hn hw
    let a' : L := ⟨a, (show H ≤ L from le_sup_left) ha⟩
    let b' : L := ⟨b, (show J ≤ L from le_sup_right) hb⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    change q b' = q (a' * b')
    rw [map_mul, show q a' = 1 from (QuotientGroup.eq_one_iff _).mpr ha, one_mul]
  have h₂ : Group.IsSolvable (L ⧸ N) := Group.isSolvable_of_surjective hf
  exact Group.isSolvable_of_subgroup_quotient N

/-! ### Action of the diagonal subgroup -/

private def roots := (Set.range X ∪ Set.range D) ∪ (secondRow ∪ Set.range Z)

private lemma root_closure : closure roots = U := by
  rw [roots, closure_union, closure_union secondRow]
  change closure (Set.range X ∪ Set.range D) ⊔ (B ⊔ C) = U
  refine le_antisymm (sup_le_sup (closure_mono Set.subset_union_left) le_rfl)
    (sup_le ((closure_le _).mpr ?_) le_sup_right)
  rintro a (ha | ⟨⟨i, j⟩, rfl⟩)
  · exact (show closure (Set.range X ∪ Set.range D) ≤ _ from le_sup_left) (subset_closure ha)
  · generalize H : closure (Set.range X ∪ Set.range D) ⊔ (B ⊔ C) = L
    have hx : X i ∈ L := by
      rw [← H]
      exact (show closure (Set.range X ∪ Set.range D) ≤ _ from le_sup_left)
        (subset_closure (.inl (Set.mem_range_self _)))
    have he : E j ∈ L := by
      rw [← H]
      exact (show B ≤ _ from le_sup_left.trans le_sup_right)
        (subset_closure (.inr (Set.mem_range_self _)))
    exact L.mul_mem (L.mul_mem (L.mul_mem hx he) (L.inv_mem hx)) (L.inv_mem he)

private lemma move_add (i j k l : ℤ) (a : P) :
    move i j (move k l a) = move (i + k) (j + l) a := by
  have h : t ^ i * u ^ j * (t ^ k * u ^ l) = t ^ (i + k) * u ^ (j + l) := by
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (u ^ j), ((tu.zpow_left k).zpow_right j).symm.eq]
    simp only [mul_assoc]
  simp only [move, ← MulAut.mul_apply, ← map_mul, h]

private lemma move_root (i j : ℤ) (a : P) (ha : a ∈ roots) : move i j a ∈ roots := by
  rcases ha with (⟨k, rfl⟩ | ⟨k, rfl⟩) | ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · rw [← moveX k 0, move_add, moveX]; exact .inl (.inl (Set.mem_range_self _))
  · rw [← moveD 0 k, move_add, moveD]; exact .inl (.inr (Set.mem_range_self _))
  · rw [← show move 0 k y = Y k by rw [moveY, sub_zero], move_add, moveY]
    exact .inr (.inl (.inl (Set.mem_range_self _)))
  · rw [← moveE k 0, move_add, moveE]; exact .inr (.inl (.inr (Set.mem_range_self _)))
  · rw [← moveZ 0 k, move_add, moveZ]; exact .inr (.inr (Set.mem_range_self _))

private lemma fixed_levels {a b g : G} (ha : Commute a g) (hb : Commute g b) (i : ℤ) :
    MulAut.conj g (level a b i) = level a b i := by rw [conj_level ha.symm, fixed hb]

private lemma double_levels {a b g : G} (ha : Commute a g) (hb : g * b = b ^ 2 * g) (i : ℤ) :
    MulAut.conj g (level a b i) = level a b i ^ 2 := by
  rw [conj_level ha.symm, show MulAut.conj g b = b ^ 2 from mul_inv_eq_iff_eq_mul.mpr hb]
  exact map_pow _ _ _

private lemma rX (i : ℤ) : MulAut.conj r (X i) = X i ^ 2 :=
  double_levels (show Commute t r from rel 1) (b := x) (rel 20) i
private lemma rY (i : ℤ) : MulAut.conj r (Y i) = Y i :=
  fixed_levels (show Commute u r from rel 4) (b := y) (rel 21) i
private lemma rZ (i : ℤ) : MulAut.conj r (Z i) = Z i :=
  fixed_levels (show Commute u r from rel 4) (b := z) (rel 22) i
private lemma rD (i : ℤ) : MulAut.conj r (D i) = D i ^ 2 :=
  double_levels (show Commute u r from rel 4) (b := d) (rel 23) i
private lemma rE (i : ℤ) : MulAut.conj r (E i) = E i :=
  fixed_levels (show Commute t r from rel 1) (b := e) (rel 24) i
private lemma sX (i : ℤ) : MulAut.conj s (X i) = X i :=
  fixed_levels (show Commute t s from rel 2) (b := x) (rel 25) i
private lemma sY (i : ℤ) : MulAut.conj s (Y i) = Y i ^ 2 :=
  double_levels (show Commute u s from rel 5) (b := y) (rel 26) i
private lemma sZ (i : ℤ) : MulAut.conj s (Z i) = Z i :=
  fixed_levels (show Commute u s from rel 5) (b := z) (rel 27) i
private lemma sD (i : ℤ) : MulAut.conj s (D i) = D i ^ 2 :=
  double_levels (show Commute u s from rel 5) (b := d) (rel 28) i
private lemma sE (i : ℤ) : MulAut.conj s (E i) = E i ^ 2 :=
  double_levels (show Commute t s from rel 2) (b := e) (rel 29) i
private lemma vX (i : ℤ) : MulAut.conj v (X i) = X i :=
  fixed_levels (show Commute t v from rel 3) (b := x) (rel 30) i
private lemma vY (i : ℤ) : MulAut.conj v (Y i) = Y i :=
  fixed_levels (show Commute u v from rel 6) (b := y) (rel 31) i
private lemma vZ (i : ℤ) : MulAut.conj v (Z i) = Z i ^ 2 :=
  double_levels (show Commute u v from rel 6) (b := z) (rel 32) i
private lemma vD (i : ℤ) : MulAut.conj v (D i) = D i :=
  fixed_levels (show Commute u v from rel 6) (b := d) (rel 33) i
private lemma vE (i : ℤ) : MulAut.conj v (E i) = E i ^ 2 :=
  double_levels (show Commute t v from rel 3) (b := e) (rel 34) i

-- Sixth roots supply the inverse to doubling, even before the corner is identified.
private lemma stable_levels {S : Set G} {g : G} {f : ℤ → G} (hm : ∀ i, f i ∈ S)
    (hsix : ∀ i, ∃ j, f j ^ 6 = f i)
    (h : (∀ i, MulAut.conj g (f i) = f i) ∨ (∀ i, MulAut.conj g (f i) = f i ^ 2)) (i : ℤ) :
    MulAut.conj g (f i) ∈ closure S ∧ MulAut.conj g⁻¹ (f i) ∈ closure S := by
  have hmem (j : ℤ) : f j ∈ closure S := subset_closure (hm j)
  have hinv (a : G) (ha : MulAut.conj g a = f i) : MulAut.conj g⁻¹ (f i) = a := by
    rw [← ha]; simp [MulAut.conj_apply, mul_assoc]
  rcases h with h | h
  · rw [h i, hinv _ (h i)]
    exact ⟨hmem i, hmem i⟩
  · obtain ⟨j, hj⟩ := hsix i
    have he : MulAut.conj g (f j ^ 3) = f i := by rw [map_pow, h j, ← pow_mul]; exact hj
    rw [h i, hinv _ he]
    exact ⟨pow_mem (hmem i) _, pow_mem (hmem j) _⟩

private def Scales (g : P) (f : ℤ → P) :=
  (∀ i, MulAut.conj g (f i) = f i) ∨ (∀ i, MulAut.conj g (f i) = f i ^ 2)

private lemma scale_normal {g : P} (hx : Scales g X) (hy : Scales g Y) (hz : Scales g Z)
    (hd : Scales g D) (he : Scales g E) : g ∈ normalizer U := by
  rw [← root_closure]
  apply normalizes
  have up {f : ℤ → P} (h : ∀ i, f (i + 1) = f i ^ 6) (i : ℤ) : ∃ j, f j ^ 6 = f i :=
    ⟨i - 1, by rw [← h, sub_add_cancel]⟩
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩))
  · exact stable_levels (S := roots) (f := X) (fun _ => .inl (.inl (Set.mem_range_self _)))
      (up (raise_six (show t * x = x ^ 6 * t from rel 10))) hx i
  · exact stable_levels (S := roots) (f := D) (fun _ => .inl (.inr (Set.mem_range_self _)))
      (up (raise_six (show u * d = d ^ 6 * u from rel 17))) hd i
  · exact stable_levels (S := roots) (f := Y) (fun _ => .inr (.inl (.inl (Set.mem_range_self _))))
      (up (raise_six (show u * y = y ^ 6 * u from rel 13))) hy i
  · exact stable_levels (S := roots) (f := E) (fun _ => .inr (.inl (.inr (Set.mem_range_self _))))
      (fun j => ⟨j + 1, (lower_six (show t * e ^ 6 = e * t from rel 18) j).symm⟩) he i
  · exact stable_levels (S := roots) (f := Z) (fun _ => .inr (.inr (Set.mem_range_self _)))
      (fun j => ⟨j + 1, (lower_six (show u * z ^ 6 = z * u from rel 15) j).symm⟩) hz i

private lemma diag_normal : T ≤ normalizer U := by
  apply (closure_le _).mpr
  intro a ha
  simp only [diagSet, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rw [← root_closure]
    apply normalizes
    intro a ha
    simpa [move] using And.intro (subset_closure (move_root 1 0 a ha))
      (subset_closure (move_root (-1) 0 a ha))
  · rw [← root_closure]
    apply normalizes
    intro a ha
    simpa [move] using And.intro (subset_closure (move_root 0 1 a ha))
      (subset_closure (move_root 0 (-1) a ha))
  · exact scale_normal (.inr rX) (.inl rY) (.inl rZ) (.inr rD) (.inl rE)
  · exact scale_normal (.inl sX) (.inr sY) (.inl sZ) (.inr sD) (.inr sE)
  · exact scale_normal (.inl vX) (.inl vY) (.inr vZ) (.inl vD) (.inr vE)

private lemma span_all : U ⊔ T = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  apply PresentedGroup.generated_by
  intro i
  have hT : ∀ b ∈ diagSet, b ∈ U ⊔ T := fun _ hb => (show T ≤ U ⊔ T from le_sup_right)
    (subset_closure hb)
  have hU : ∀ b ∈ roots, b ∈ U ⊔ T := by
    rw [← root_closure]
    exact fun _ hb => (show closure roots ≤ _ from le_sup_left) (subset_closure hb)
  fin_cases i
  · exact hT t (by simp [diagSet])
  · exact hT u (by simp [diagSet])
  · exact hT r (by simp [diagSet])
  · exact hT s (by simp [diagSet])
  · exact hT v (by simp [diagSet])
  · exact hU x (.inl (.inl ⟨0, level_zero _ _⟩))
  · exact hU y (.inr (.inl (.inl ⟨0, level_zero _ _⟩)))
  · exact hU z (.inr (.inr ⟨0, level_zero _ _⟩))
  · exact hU d (.inl (.inr ⟨0, level_zero _ _⟩))
  · exact hU e (.inr (.inl (.inr ⟨0, level_zero _ _⟩)))

private lemma soluble : Group.IsSolvable P := by
  have := first_comm
  have := second_comm
  have := third_comm
  have := diag_comm
  have h := solvable_sup diag_normal (solvable_sup first_normal inferInstance
    (solvable_sup second_normal inferInstance inferInstance)) inferInstance
  rw [span_all] at h
  exact Group.isSolvable_of_surjective (f := (⊤ : Subgroup P).subtype)
    (fun a => ⟨⟨a, trivial⟩, rfl⟩)

/-! ### Central sections -/

private lemma action_closure {S : Set G} {g : G} (n : ℕ) (hc : IsMulCommutative (closure S))
    (h : ∀ a ∈ S, MulAut.conj g a = a ^ n) (a : G) (ha : a ∈ closure S) :
    MulAut.conj g a = a ^ n := by
  induction ha using closure_induction with
  | mem a ha => exact h _ ha
  | one => simp
  | mul a b ha hb ia ib =>
    rw [map_mul, ia, ib, (show Commute a b from setLike_mul_comm ha hb).mul_pow]
  | inv a _ ia => rw [map_inv, ia, inv_pow]

private lemma rW (i j : ℤ) : MulAut.conj r (W i j) = W i j ^ 2 := by
  have he : ⁅X i ^ 2, E j⁆ = MulAut.conj (X i) (W i j) * W i j := by
    rw [W, MulAut.conj_apply, commutatorElement_def, commutatorElement_def, sq]; group
  rw [W, map_commutatorElement, rX, rE, he, fixed (XW i i j), sq]
  rfl

private lemma drop_row {F : Type*} [Group F] (q : G →* F) (g a b : G)
    (ha : MulAut.conj g a = a ^ 2) (hb : MulAut.conj g b = b)
    (hc : Commute (q (a * b)) (q g)) : q (a * b) = q b := by
  have he : ⁅g, a * b⁆ = a := by
    rw [commutatorElement_def, ← MulAut.conj_apply g (a * b), map_mul, ha, hb, sq]
    group
  have hq : q a = 1 := by
    rw [← he, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hc.symm
  rw [map_mul, hq, one_mul]

-- Splitting off the three rows works in every quotient, with no uniqueness of normal forms.
private lemma central_diagonal (q : P →* G) (a : P) (hc : ∀ g, Commute (q a) (q g)) :
    q a ∈ T.map q := by
  obtain ⟨w, hw, l, hl, rfl⟩ := split_sup diag_normal (show a ∈ U ⊔ T by rw [span_all]; trivial)
  obtain ⟨a, ha, m, hm, rfl⟩ := split_sup first_normal hw
  obtain ⟨b, hb, c, hc', rfl⟩ := split_sup second_normal hm
  have hT (g : P) (hg : g ∈ diagSet) : MulAut.conj g l = l := by
    have := diag_comm
    exact fixed (show Commute g l from setLike_mul_comm (show g ∈ T from subset_closure hg) hl)
  have hA : MulAut.conj r a = a ^ 2 := by
    refine action_closure 2 first_comm ?_ a ha
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
    · exact rX i
    · exact rD i
    · exact rW i j
  have hB : MulAut.conj s b = b ^ 2 := by
    refine action_closure 2 second_comm ?_ b hb
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact sY i
    · exact sE i
  have hC : MulAut.conj v c = c ^ 2 := by
    refine action_closure 2 third_comm ?_ c hc'
    rintro _ ⟨i, rfl⟩; exact vZ i
  have hB' : MulAut.conj r b = b := by
    simpa only [pow_one] using action_closure (g := r) 1 second_comm (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · rw [rY, pow_one]
      · rw [rE, pow_one]) b hb
  have hC' (g : P) (hg : ∀ i, MulAut.conj g (Z i) = Z i) : MulAut.conj g c = c := by
    simpa only [pow_one] using action_closure (g := g) 1 third_comm (by
      rintro _ ⟨i, rfl⟩; rw [hg, pow_one]) c hc'
  rw [mul_assoc a, mul_assoc b] at hc ⊢
  have h₁ := drop_row q r a (b * (c * l)) hA (by
    rw [map_mul, map_mul, hB', hC' r rZ, hT r (by simp [diagSet])]) (hc r)
  rw [h₁] at hc ⊢
  have h₂ := drop_row q s b (c * l) hB (by
    rw [map_mul, hC' s sZ, hT s (by simp [diagSet])]) (hc s)
  rw [h₂] at hc ⊢
  rw [drop_row q v c l hC (hT v (by simp [diagSet])) (hc v)]
  exact mem_map_of_mem _ hl

private lemma fg_subgroup_of_comm [hG : Group.FG G] [IsMulCommutative G] (L : Subgroup G) :
    Group.FG L := by
  let : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  have hfin : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.mpr (by infer_instance)
  have hnoe : IsNoetherian ℤ (Additive G) := isNoetherian_of_isNoetherianRing_of_finite _ _
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff_add_fg]
  exact (Submodule.fg_iff_addSubgroup_fg L.toAddSubgroup.toIntSubmodule).mp
    (IsNoetherian.noetherian _)

-- The proof works for H / (H ∩ K): this is the requested H / K when K ≤ H.
private lemma sections (H K : Subgroup P) [K.Normal]
    (hc : ∀ a ∈ H, ∀ b : P, a * b * a⁻¹ * b⁻¹ ∈ K) : Group.FG (H ⧸ K.subgroupOf H) := by
  let q := QuotientGroup.mk' K
  let f := q.comp H.subtype
  have hker : K.subgroupOf H = f.ker := by
    ext a
    exact (QuotientGroup.eq_one_iff (N := K) _).symm
  let j := q.comp T.subtype
  let L := f.range.comap j
  have := diag_comm
  have hfin : Finite diagSet := by unfold diagSet; infer_instance
  have hfg : Group.FG L := fg_subgroup_of_comm L
  let φ : L →* f.range := (j.comp L.subtype).codRestrict f.range fun a => a.2
  have hφ : Function.Surjective φ := by
    rintro ⟨b, hb⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := hb
    have he : q a ∈ T.map q := by
      apply central_diagonal q a
      intro b
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff (N := K) _).mpr (hc a ha b)
    obtain ⟨l, hl, he⟩ := he
    have hm : (⟨l, hl⟩ : T) ∈ L := ⟨⟨a, ha⟩, he.symm⟩
    exact ⟨⟨⟨l, hl⟩, hm⟩, Subtype.ext he⟩
  let iso := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivRange f)
  exact Group.fg_of_surjective (f := iso.symm.toMonoidHom.comp φ) (iso.symm.surjective.comp hφ)

/-! ### Rational affine action detecting the corner -/

private abbrev V := ℚ × ℚ × ℚ

private def affineGen : Fin 10 → Equiv.Perm V :=
  ![⟨fun p => (p.1, p.2.1 / 6, p.2.2), fun p => (p.1, p.2.1 * 6, p.2.2),
      by intro p; ext <;> simp, by intro p; ext <;> simp⟩,
    ⟨fun p => (p.1, p.2.1, p.2.2 / 6), fun p => (p.1, p.2.1, p.2.2 * 6),
      by intro p; ext <;> simp, by intro p; ext <;> simp⟩,
    ⟨fun p => (p.1 * 2, p.2), fun p => (p.1 / 2, p.2),
      by intro p; ext <;> simp, by intro p; ext <;> simp⟩,
    ⟨fun p => (p.1 * 2, p.2.1 * 2, p.2.2), fun p => (p.1 / 2, p.2.1 / 2, p.2.2),
      by intro p; ext <;> simp, by intro p; ext <;> simp⟩,
    ⟨fun p => (p.1 * 2, p.2.1 * 2, p.2.2 * 2), fun p => (p.1 / 2, p.2.1 / 2, p.2.2 / 2),
      by intro p; ext <;> simp, by intro p; ext <;> simp⟩,
    ⟨fun p => (p.1 + p.2.1, p.2), fun p => (p.1 - p.2.1, p.2),
      by intro p; simp, by intro p; simp⟩,
    ⟨fun p => (p.1, p.2.1 + p.2.2, p.2.2), fun p => (p.1, p.2.1 - p.2.2, p.2.2),
      by intro p; simp, by intro p; simp⟩,
    ⟨fun p => (p.1, p.2.1, p.2.2 + 1), fun p => (p.1, p.2.1, p.2.2 - 1),
      by intro p; simp, by intro p; simp⟩,
    ⟨fun p => (p.1 + p.2.2, p.2), fun p => (p.1 - p.2.2, p.2),
      by intro p; simp, by intro p; simp⟩,
    ⟨fun p => (p.1, p.2.1 + 1, p.2.2), fun p => (p.1, p.2.1 - 1, p.2.2),
      by intro p; simp, by intro p; simp⟩]

private lemma affine_rel (i : Fin 43) : (equations affineGen i).1 = (equations affineGen i).2 := by
  apply Equiv.ext
  intro p
  fin_cases i <;>
    simp [equations, affineGen, pow_succ, Equiv.Perm.mul_apply] <;>
    ring

private def action : P →* Equiv.Perm V := PresentedGroup.toGroup (f := affineGen) (by
  rintro _ ⟨i, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one]
  have h := eval_eqns (FreeGroup.lift affineGen) i
  simp only [FreeGroup.lift_apply_of] at h
  exact (congrArg Prod.fst h).trans ((affine_rel i).trans (congrArg Prod.snd h).symm))

private lemma act_gen (i : Fin 10) : action (gen i) = affineGen i := PresentedGroup.toGroup.of _

private def shift (q : ℚ) : Equiv.Perm V :=
  ⟨fun p => (p.1 + q, p.2), fun p => (p.1 - q, p.2), by intro p; simp, by intro p; simp⟩

private lemma act_X (n : ℕ) (p : V) :
    action (X (-(n : ℤ))) p = (p.1 + p.2.1 / 6 ^ n, p.2) := by
  induction n generalizing p with
  | zero =>
    change action (level t x _) p = _
    rw [Nat.cast_zero, neg_zero, level_zero, act_gen]
    simp [affineGen]
  | succ n ih =>
    rw [Nat.cast_succ, show -((n : ℤ) + 1) = -1 + -n by omega]
    change action (level t x _) p = _
    rw [level_add, zpow_neg_one, MulAut.conj_apply, inv_inv, map_mul, map_mul,
      map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, act_gen]
    change (p.1 + p.2.1 / 6 / 6 ^ n, p.2.1 / 6 * 6, p.2.2) = _
    ext <;> simp [pow_succ]
    ring

private lemma act_corner (n : ℕ) : action (W (-(n : ℤ)) 0) = shift (1 / 6 ^ n) := by
  rw [W, show E 0 = e from level_zero _ _, map_commutatorElement, act_gen]
  apply mul_right_cancel (b := affineGen 9 * action (X (-(n : ℤ))))
  rw [commutatorElement_def, show ∀ a b : Equiv.Perm V,
    a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by intros; group]
  apply Equiv.ext
  intro p
  simp only [Equiv.Perm.mul_apply, act_X]
  change (p.1 + (p.2.1 + 1) / 6 ^ n, p.2.1 + 1, p.2.2) =
    (p.1 + p.2.1 / 6 ^ n + 1 / 6 ^ n, p.2.1 + 1, p.2.2)
  rw [add_div, add_assoc]

/-! ### An ascending chain of normal subgroups -/

private def Denom (n : ℕ) (q : ℚ) := ∃ (k : ℕ) (m : ℤ), q * 6 ^ n * 2 ^ k = m

-- The preimage of the translations by 6⁻ⁿ ℤ[1/2] in the first coordinate.
private def step (n : ℕ) : Subgroup P where
  carrier := {a | ∃ q, Denom n q ∧ action a = shift q}
  one_mem' := by
    refine ⟨0, ⟨0, 0, by simp⟩, ?_⟩
    rw [map_one]
    exact Equiv.ext fun p => by simp [shift]
  mul_mem' := by
    rintro a b ⟨q, ⟨k, m, hm⟩, hq⟩ ⟨p, ⟨l, j, hj⟩, hp⟩
    refine ⟨q + p, ⟨k + l, m * 2 ^ l + j * 2 ^ k, ?_⟩, ?_⟩
    · push_cast
      rw [← hm, ← hj, pow_add]
      ring
    · rw [map_mul, hq, hp]
      apply Equiv.ext
      intro a
      simp [Equiv.Perm.mul_apply, shift]
      ring
  inv_mem' := by
    rintro a ⟨q, ⟨k, m, hm⟩, hq⟩
    refine ⟨-q, ⟨k, -m, by simp [hm]⟩, ?_⟩
    rw [map_inv, hq]
    apply Equiv.ext
    intro p
    change (p.1 - q, p.2) = (p.1 + -q, p.2)
    rw [sub_eq_add_neg]

private def factor : Fin 10 → ℚ := ![1, 1, 2, 2, 2, 1, 1, 1, 1, 1]

private lemma affine_shift (i : Fin 10) (q : ℚ) :
    MulAut.conj (action (gen i)) (shift q) = shift (q * factor i) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, act_gen]
  apply Equiv.ext
  intro p
  fin_cases i <;> simp [Equiv.Perm.mul_apply, affineGen, shift, factor] <;> ring

private lemma step_normal (n : ℕ) : (step n).Normal := by
  apply normalizer_eq_top_iff.mp
  apply (Subgroup.eq_top_iff' _).mpr
  apply PresentedGroup.generated_by
  intro i
  have hi : factor i = 1 ∨ factor i = 2 := by fin_cases i <;> simp [factor]
  apply mem_normalizer_iff.mpr
  intro a
  constructor
  · rintro ⟨q, ⟨k, m, hm⟩, hq⟩
    refine ⟨q * factor i, ?_, ?_⟩
    · rcases hi with h | h <;> rw [h]
      · rw [mul_one]; exact ⟨k, m, hm⟩
      · refine ⟨k, m * 2, ?_⟩
        push_cast
        rw [← hm]
        ring
    · rw [map_mul, map_mul, map_inv, hq]
      exact affine_shift i q
  · rintro ⟨q, ⟨k, m, hm⟩, hq⟩
    refine ⟨q / factor i, ?_, ?_⟩
    · rcases hi with h | h <;> rw [h]
      · rw [div_one]; exact ⟨k, m, hm⟩
      · refine ⟨k + 1, m, ?_⟩
        rw [pow_succ, ← hm]
        ring
    · apply (MulAut.conj (action (gen i))).injective
      rw [affine_shift, div_mul_cancel₀ q (by rcases hi with h | h <;> rw [h] <;> norm_num)]
      simpa only [map_mul, map_inv, MulAut.conj_apply] using hq

private lemma step_lt (n : ℕ) : step n < step (n + 1) := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro a ⟨q, ⟨k, m, hm⟩, hq⟩
    refine ⟨q, ⟨k, m * 6, ?_⟩, hq⟩
    push_cast
    rw [pow_succ, ← hm]
    ring
  · intro h
    have hw : W (-((n + 1 : ℕ) : ℤ)) 0 ∈ step (n + 1) :=
      ⟨1 / 6 ^ (n + 1), ⟨0, 1, by simp⟩, act_corner _⟩
    obtain ⟨q, ⟨k, m, hm⟩, hq⟩ := h hw
    rw [act_corner] at hq
    have he : 1 / (6 : ℚ) ^ (n + 1) = q := by
      simpa [shift] using congrArg (fun σ : Equiv.Perm V => (σ (0, 0, 0)).1) hq
    have hrat : (2 : ℚ) ^ k = 6 * m := by
      rw [← he, pow_succ] at hm
      rw [← hm]
      field_simp
    have hint : (2 : ℤ) ^ k = 6 * m := by exact_mod_cast hrat
    have hd : (3 : ℕ) ∣ 2 ^ k := by
      apply Int.natCast_dvd_natCast.mp
      push_cast
      exact ⟨2 * m, by rw [hint]; ring⟩
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

private lemma not_max_n : ¬ WellFoundedGT {N : Subgroup P // N.Normal} := by
  intro h
  let f : ℕ → {N : Subgroup P // N.Normal} := fun n => ⟨step n, step_normal n⟩
  obtain ⟨_, ⟨n, rfl⟩, hm⟩ := h.has_min (Set.range f) (Set.range_nonempty f)
  exact hm _ (Set.mem_range_self (n + 1)) (step_lt n)

/-- **A finitely presented soluble group without max-n with finitely generated central sections.**
There exists a finitely presented soluble group $G$ failing the maximal condition on normal
subgroups such that every central section $H/K$ is finitely generated, where $K$ is normal in
$G$, $K \le H$ and $[H,G] \le K$. The construction is derived here.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 8.47
(not read; unverified); resolution credited to
[Yu. V. Sosnovskii, *Finitely presented solvable groups that do not satisfy the maximal condition
for normal subgroups*, Math. Notes 36 (1984) (pp. 577–580)
(not read; unverified)][sosnovskii1984solvable]. -/
theorem finitelyPresentedSolubleCentralSectionsFG_holds :
    finitelyPresentedSolubleCentralSectionsFG := by
  have : Finite relators := Set.finite_range _
  exact ⟨P, inferInstance, inferInstance, soluble, not_max_n, fun H K _ _ => sections H K⟩

end MathlibExt.GroupTheory.FinitelyPresentedSolubleMaxNCentralSectionsKourovka8Problem47Wanted
