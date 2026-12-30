/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import MathlibExt.GroupTheory.DicksonPGL2Wild
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases

/-!
# Subgroups of prime index in two projective groups

In each special linear group we give two matrices and list the subgroup
they generate, starting at the identity. Each subsequent row is reached
from an earlier one, and both left products stay in the list. The prime index
is preserved in the projective quotient because the list has fewer elements
than the quotient.
-/

namespace MaximalHall
open Matrix

private abbrev SL (p : ℕ) := SpecialLinearGroup (Fin 2) (ZMod p)

private abbrev Entry := ℕ × ℕ × ℕ × ℕ

private def product (p : ℕ) (r s : Entry) : Entry :=
  let (a, b, c, d) := r
  let (e, f, g, h) := s
  ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)

variable {p : ℕ} [NeZero p]

private def code (g : SL p) : Entry := ((g.1 0 0).val, (g.1 0 1).val, (g.1 1 0).val, (g.1 1 1).val)

private theorem code_mul (g h : SL p) : code (g * h) = product p (code g) (code h) := by
  simp [code, product, Matrix.mul_apply, Fin.sum_univ_two, ZMod.val_add, ZMod.val_mul]

private theorem code_injective : Function.Injective (code (p := p)) := by
  intro g h e
  simp only [code, Prod.mk.injEq, (ZMod.val_injective p).eq_iff] at e
  ext i j
  fin_cases i <;> fin_cases j
  exacts [e.1, e.2.1, e.2.2.1, e.2.2.2]

-- `insert` prepends new rows, so reversing gives discovery order. Expand row `k` by
-- both generators, falling back to the identity if the search has already finished.
private def reach (a b : SL p) : ℕ → List Entry
  | 0 => [code (1 : SL p)]
  | k + 1 =>
    let l := reach a b k
    let r := l.reverse[k]?.getD (code (1 : SL p))
    (l.insert (product p (code a) r)).insert (product p (code b) r)

private theorem lift_table (n : ℕ) (a b : SL p)
    (check :
      let rows := reach a b n
      rows.length = n ∧ ∀ r ∈ rows, product p (code a) r ∈ rows ∧ product p (code b) r ∈ rows) :
    ∃ H : Subgroup (SL p), Nat.card H = n := by
  obtain ⟨len, next⟩ := check
  let H := Subgroup.closure {a, b}
  have sound (k) : code (1 : SL p) ∈ reach a b k ∧ ∀ r ∈ reach a b k, ∃ g ∈ H, code g = r := by
    induction k with
    | zero => simpa [reach] using ⟨1, H.one_mem, rfl⟩
    | succ k ih =>
      obtain ⟨g, hg, hr⟩ : ∃ g ∈ H, code g = (reach a b k).reverse[k]?.getD (code (1 : SL p)) := by
        cases e : (reach a b k).reverse[k]? with
        | none => exact ⟨1, H.one_mem, rfl⟩
        | some r => exact ih.2 r (List.mem_reverse.1 (List.mem_of_getElem? e))
      simp only [reach, List.mem_insert_iff, ← hr, ← code_mul]
      refine ⟨.inr (.inr ih.1), ?_⟩
      rintro r (rfl | rfl | hr)
      · exact ⟨b * g, mul_mem (Subgroup.subset_closure (by simp)) hg, rfl⟩
      · exact ⟨a * g, mul_mem (Subgroup.subset_closure (by simp)) hg, rfl⟩
      · exact ih.2 r hr
  -- In a finite group, left multiplication by the generators reaches the whole subgroup from 1.
  have complete (g) (hg : g ∈ H) : code g ∈ reach a b n := by
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at hg
    induction hg using Submonoid.closure_induction_left with
    | one => exact (sound n).1
    | mul_left x hx y _ ih =>
      rw [code_mul]
      rcases hx with rfl | rfl
      exacts [(next _ ih).1, (next _ ih).2]
  have nodup (k) : (reach a b k).Nodup := by
    induction k with
    | zero => exact List.nodup_singleton _
    | succ k ih => exact (ih.insert).insert
  refine ⟨H, ?_⟩
  rw [← len, ← List.toFinset_card_of_nodup (nodup n), ← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective
    (fun g => ⟨code g.1, by simpa using complete g g.2⟩ : H → (reach a b n).toFinset)
    ⟨fun g h e => Subtype.ext (code_injective (congrArg Subtype.val e)), fun ⟨r, hr⟩ => ?_⟩
  obtain ⟨g, hg, rfl⟩ := (sound n).2 r (by simpa using hr)
  exact ⟨⟨g, hg⟩, rfl⟩

private theorem quotient_index {G K : Type*} [Group G] [Group K] [Finite G]
    (φ : G →* K) (onto : Function.Surjective φ) {p : ℕ} (hp : p.Prime)
    (H : Subgroup G) (hi : H.index = p) (lt : Nat.card H < Nat.card K) :
    (H.map φ).index = p := by
  have d := H.index_map_dvd onto
  rw [hi] at d
  rcases (Nat.dvd_prime hp).mp d with e | e
  · have hc := H.card_map_dvd φ
    rw [Subgroup.index_eq_one.mp e, Subgroup.card_top] at hc
    exact (lt.not_ge (Nat.le_of_dvd Nat.card_pos hc)).elim
  · exact e

private theorem project (p n d m : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (table : ∃ H : Subgroup (SL p), Nat.card H = n)
    (order : p * (p ^ 2 - 1) / 2 = m) (idx : (p ^ 2 - 1) * (p ^ 2 - p) / (p - 1) / n = p)
    (lt : n < m) (mul : d * p = m) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) = m ∧
    ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)), Nat.card H = d := by
  have hc := MetaMathlibExt.Dickson.card_projectiveSpecialLinearGroup_fin_two p (ZMod p) hp
  rw [ZMod.card, order] at hc
  obtain ⟨H, h⟩ := table
  let N := Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod p))
  have hi : H.index = p := by
    rw [Subgroup.index_eq_card_div, h, card_SL_field, ZMod.card, Fin.prod_univ_two]
    simpa using idx
  let K := H.map (QuotientGroup.mk' N)
  have he : K.index = p := quotient_index _ (QuotientGroup.mk'_surjective N)
    Fact.out H hi (h.trans_lt (lt.trans_eq hc.symm))
  have eq : Nat.card K * K.index = m := K.card_mul_index.trans hc
  rw [he] at eq
  exact ⟨hc, K, Nat.eq_of_mul_eq_mul_right (Fact.out : Nat.Prime p).pos (eq.trans mul.symm)⟩

/-- The projective special linear group of degree two over the field of order
seven has order 168 and a subgroup of order 24. -/
public theorem seven_table :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = 168 ∧
    ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)), Nat.card H = 24 := by
  refine @project 7 48 24 168 ⟨by decide⟩ (by decide) ?_ rfl rfl (by decide) rfl
  exact lift_table 48 ⟨!![0, 6; 1, 0], by decide⟩ ⟨!![2, 1; 4, 6], by decide⟩ (by decide +kernel)

/-- The projective special linear group of degree two over the field of order
eleven has order 660 and a subgroup of order 60. -/
public theorem eleven_table :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) = 660 ∧
    ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)), Nat.card H = 60 := by
  refine @project 11 120 60 660 ⟨by decide⟩ (by decide) ?_ rfl rfl (by decide) rfl
  exact lift_table 120 ⟨!![0, 10; 1, 0], by decide⟩ ⟨!![0, 2; 5, 1], by decide⟩ (by decide +kernel)

end MaximalHall
