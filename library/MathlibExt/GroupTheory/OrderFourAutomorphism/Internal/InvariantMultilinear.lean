/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.GroupWithZero.Subgroup
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-!
# Invariant subgroups on which an equivariant multilinear map is small

Let a group `B` act on a finite abelian group `V` and an abelian group `F`, and let
`f : V × ⋯ × V → F` be `B`-equivariant and multilinear. If `f` takes values in a `B`-invariant
subgroup `F₁` on a subgroup of `V` of index `n`, it does so on a `B`-invariant subgroup of index
bounded in terms of `n` and the number of arguments (`exists_invariant`). The sum of the translates
of a subgroup of index `n` is a sum of at most `log₂ n + 1` translates, and the arguments are made
invariant one at a time.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.InvariantMultilinear

open scoped Pointwise

variable {B V F : Type*} [Group B] [AddCommGroup V] [DistribMulAction B V] [AddCommGroup F]
  [DistribMulAction B F]

/-- The subgroup `M` is stable under the action of `B`. -/
private def Inv (M : AddSubgroup V) : Prop := ∀ b : B, ∀ x ∈ M, b • x ∈ M

private theorem smul_le_of_inv {M S : AddSubgroup V} (hM : Inv (B := B) M) (hSM : S ≤ M) (b : B) :
    b • S ≤ M := fun x hx => by
  have h1 := hM b _ (hSM (AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx))
  rwa [smul_inv_smul] at h1

/-- The sum of the translates `b • S`, for `b` in a list. -/
private def trSup (l : List B) (S : AddSubgroup V) : AddSubgroup V := l.foldr
    (fun b T => b • S ⊔ T) ⊥

/-- The intersection of the translates `b • S`, for `b` in a list. -/
private def trInf (l : List B) (S : AddSubgroup V) : AddSubgroup V := l.foldr
    (fun b T => b • S ⊓ T) ⊤

private theorem trSup_cons (b : B) (l : List B) (S : AddSubgroup V) :
    trSup (b :: l) S = b • S ⊔ trSup l S := rfl

private theorem trInf_cons (b : B) (l : List B) (S : AddSubgroup V) :
    trInf (b :: l) S = b • S ⊓ trInf l S := rfl

private theorem trSup_le {l : List B} {S P : AddSubgroup V} (h : ∀ b ∈ l, b • S ≤ P) :
    trSup l S ≤ P := by
  induction l with
  | nil => exact bot_le
  | cons b l ih =>
    rw [trSup_cons]
    exact sup_le (h b List.mem_cons_self) (ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

private theorem trInf_le {l : List B} {S : AddSubgroup V} {b : B} (hb : b ∈ l) :
    trInf l S ≤ b • S := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    rw [trInf_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact inf_le_left
    · exact inf_le_right.trans (ih hb)

private theorem index_trInf_le (l : List B) (S : AddSubgroup V) :
    (trInf l S).index ≤ S.index ^ l.length := by
  induction l with
  | nil => simp [trInf]
  | cons b l ih =>
    rw [trInf_cons, List.length_cons, pow_succ]
    refine AddSubgroup.index_inf_le.trans ?_
    rw [AddSubgroup.index_smul, mul_comm]
    exact Nat.mul_le_mul_right _ ih

/-- **Few translates suffice.** Let `V` be finite. For a subgroup `S` of `V`, some list of at most
`log₂ |V : S| + 1` elements of `B`, one of them `1`, is such that the sum of the translates of `S`
by its elements contains every translate of `S`. -/
private theorem exists_list [Finite V] (S : AddSubgroup V) :
    ∃ l : List B, l.length ≤ Nat.log 2 S.index + 1 ∧ 1 ∈ l ∧ ∀ b : B, b • S ≤ trSup l S := by
  classical
  have key : ∀ (n : ℕ) (T : AddSubgroup V), T.index ≤ n → ∃ l : List B,
      l.length ≤ Nat.log 2 T.index ∧ ∀ b : B, b • S ≤ T ⊔ trSup l S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hT
      by_cases h : ∀ b : B, b • S ≤ T
      · exact ⟨[], by simp, fun b => le_sup_of_le_left (h b)⟩
      · push Not at h
        obtain ⟨b, hb⟩ := h
        let T' := T ⊔ b • S
        have hlt : T < T' := lt_of_le_of_ne le_sup_left fun he => hb (he ▸ le_sup_right)
        have h0 : T'.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
        have hmul := AddSubgroup.relIndex_mul_index hlt.le
        have hT0 : T.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
        have hrel : 2 ≤ T.relIndex T' := by
          have h1 : T.relIndex T' ≠ 0 := fun he => hT0 (by rw [← hmul, he, zero_mul])
          have h2 : T.relIndex T' ≠ 1 := fun he => hlt.not_ge (AddSubgroup.relIndex_eq_one.mp he)
          omega
        have h2 : 2 * T'.index ≤ T.index := by
          rw [← hmul]
          exact Nat.mul_le_mul_right _ hrel
        obtain ⟨l, hl, hl'⟩ := ih T'.index (by omega) T' le_rfl
        refine ⟨b :: l, ?_, fun c => (hl' c).trans ?_⟩
        · rw [List.length_cons]
          have h3 : Nat.log 2 T'.index + 1 = Nat.log 2 (2 * T'.index) := by
            rw [mul_comm, Nat.log_mul_base (by norm_num) h0]
          rw [← Nat.lt_iff_add_one_le] at *
          calc l.length ≤ Nat.log 2 T'.index := hl
            _ < Nat.log 2 (2 * T'.index) := by omega
            _ ≤ Nat.log 2 T.index := Nat.log_mono_right h2
        · rw [trSup_cons, ← sup_assoc]
  obtain ⟨l, hl, hl'⟩ := key S.index S le_rfl
  refine ⟨1 :: l, by simpa using hl, List.mem_cons_self, fun b => (hl' b).trans ?_⟩
  rw [trSup_cons, one_smul]

private theorem inv_trSup {S : AddSubgroup V} {l : List B}
    (hl : ∀ b : B, b • S ≤ trSup l S) :
    Inv (B := B) (trSup l S) := by
  intro c x hx
  have hle : trSup l S ≤ (trSup l S).comap (DistribSMul.toAddMonoidHom V c) := by
    refine trSup_le fun b _ y hy => ?_
    refine hl (c * b) (AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr ?_)
    change (c * b)⁻¹ • c • y ∈ S
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
    exact AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy
  exact hle hx

/-- The index bound in `exists_invariant`, for a subgroup of index `n` and `j` arguments. -/
def bound (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => bound n j ^ (Nat.log 2 (bound n j) + 1)

private theorem bound_pos {n : ℕ} (hn : 0 < n) : ∀ j, 0 < bound n j
  | 0 => hn
  | j + 1 => Nat.pow_pos (bound_pos hn j)

/-- **Invariant subgroups.** Let `V` be finite, and let `f` be a `B`-equivariant multilinear map of
`k` arguments from `V` to `F`. If `f` takes values in a `B`-invariant subgroup `F₁` on a subgroup
`S`, it does so on a `B`-invariant subgroup of index at most `bound S.index k`. -/
theorem exists_invariant [Finite V] {k : ℕ}
    (f : MultilinearMap (RingHom.id ℤ) (fun _ : Fin k => V) F)
    (hf : ∀ (b : B) (v : Fin k → V), f (fun i => b • v i) = b • f v) (F₁ : AddSubgroup F)
    (hF₁ : ∀ b : B, ∀ x ∈ F₁, b • x ∈ F₁) (S : AddSubgroup V)
    (hS : ∀ v : Fin k → V, (∀ i, v i ∈ S) → f v ∈ F₁) :
    ∃ M : AddSubgroup V, (∀ b : B, ∀ x ∈ M, b • x ∈ M) ∧ M.index ≤ bound S.index k ∧
      ∀ v : Fin k → V, (∀ i, v i ∈ M) → f v ∈ F₁ := by
  classical
  have hS0 : 0 < S.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have claim : ∀ j ≤ k, ∃ M S' : AddSubgroup V, Inv (B := B) M ∧ S' ≤ M ∧
      S'.index ≤ bound S.index j ∧ ∀ v : Fin k → V,
        (∀ i : Fin k, ((i : ℕ) < j → v i ∈ M) ∧ (j ≤ (i : ℕ) → v i ∈ S')) → f v ∈ F₁ := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨⊤, S, fun _ _ _ => AddSubgroup.mem_top _, le_top, le_rfl,
        fun v hv => hS v fun i => (hv i).2 (Nat.zero_le _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨M, S', hM, hSM, hSi, hP⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨l, hl, h1l, hlS⟩ := exists_list (B := B) S'
      have hinf : trInf l S' ≤ trSup l S' := by
        have h1 := trInf_le (S := S') h1l
        rw [one_smul] at h1
        have h2 := hlS 1
        rw [one_smul] at h2
        exact h1.trans h2
      refine ⟨trSup l S', trInf l S', inv_trSup hlS, hinf, ?_, ?_⟩
      · refine (index_trInf_le l S').trans ?_
        calc S'.index ^ l.length ≤ bound S.index j ^ l.length := Nat.pow_le_pow_left hSi _
          _ ≤ bound S.index j ^ (Nat.log 2 (bound S.index j) + 1) :=
              Nat.pow_le_pow_right (bound_pos hS0 j)
                (hl.trans (Nat.succ_le_succ (Nat.log_mono_right hSi)))
      · intro v hv
        let j' : Fin k := ⟨j, hj⟩
        let P : AddSubgroup V :=
          { carrier := {x | f (Function.update v j' x) ∈ F₁}
            zero_mem' := by
              change f (Function.update v j' 0) ∈ F₁
              rw [f.map_update_zero]
              exact zero_mem _
            add_mem' := fun {x y} hx hy => by
              change f (Function.update v j' (x + y)) ∈ F₁
              rw [f.map_update_add]
              exact add_mem hx hy
            neg_mem' := fun {x} hx => by
              change f (Function.update v j' (-x)) ∈ F₁
              have h1 : f (Function.update v j' (-x)) = -f (Function.update v j' x) := by
                rw [eq_neg_iff_add_eq_zero, ← f.map_update_add, neg_add_cancel, f.map_update_zero]
              rw [h1]
              exact neg_mem hx }
        have hMle : trSup l S' ≤ M := trSup_le fun b _ => smul_le_of_inv hM hSM b
        have htr : ∀ b ∈ l, b • S' ≤ P := fun b hb x hx => by
          change f (Function.update v j' x) ∈ F₁
          have h1 := hf b (fun i => b⁻¹ • Function.update v j' x i)
          simp only [smul_inv_smul] at h1
          rw [show (fun i => Function.update v j' x i) = Function.update v j' x from rfl] at h1
          rw [h1]
          refine hF₁ b _ (hP _ fun i => ⟨fun hi => ?_, fun hi => ?_⟩)
          · have hne : i ≠ j' := fun he => by
              rw [he] at hi
              exact lt_irrefl _ hi
            rw [Function.update_of_ne hne]
            exact hM _ _ (hMle ((hv i).1 (Nat.lt_succ_of_lt hi)))
          · by_cases he : i = j'
            · rw [he, Function.update_self]
              exact AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx
            · rw [Function.update_of_ne he]
              have hi' : j + 1 ≤ (i : ℕ) := by
                have : (i : ℕ) ≠ j := fun h => he (Fin.ext h)
                omega
              exact AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (trInf_le hb ((hv i).2 hi'))
        have h2 := trSup_le htr ((hv j').1 (Nat.lt_succ_self j))
        change f (Function.update v j' (v j')) ∈ F₁ at h2
        rwa [Function.update_eq_self] at h2
  obtain ⟨M, S', hM, hSM, hSi, hP⟩ := claim k le_rfl
  refine ⟨M, hM, ?_, fun v hv => hP v fun i => ⟨fun _ => hv i, fun hi => absurd i.2 (by omega)⟩⟩
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
    (AddSubgroup.index_dvd_of_le hSM)).trans hSi

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.InvariantMultilinear
