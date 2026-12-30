/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.GroupCoherence

/-!
# Proper powers and a change of free generators
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.RootLemma

open FreeGroup MathlibExt.GroupTheory.Internal.Freiheitssatz

section Blocks

variable {X : Type*} [DecidableEq X] (x : X) (β : ℤ)

private def blk (p : X × Bool) : List (Option X × Bool) :=
  if p.1 = x then powList none (if p.2 then β else -β) else [(some p.1, p.2)]

-- The substitution replacing one letter by an integral power of a new one.
def psi0 : FreeGroup X →* FreeGroup (Option X) :=
  FreeGroup.lift fun w => if w = x then FreeGroup.of none ^ β else FreeGroup.of (some w)

private theorem mk_blk (p : X × Bool) :
    FreeGroup.mk (blk x β p) = if p.2 then psi0 x β (FreeGroup.of p.1)
      else (psi0 x β (FreeGroup.of p.1))⁻¹ := by
  obtain ⟨w, b⟩ := p
  by_cases hw : w = x
  · subst hw
    cases b <;> simp [blk, psi0, mk_powList, zpow_neg]
  · cases b <;> simp [blk, psi0, hw, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

private theorem psi0_mk (L : List (X × Bool)) :
    psi0 x β (FreeGroup.mk L) = FreeGroup.mk (L.flatMap (blk x β)) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    conv_lhs => rw [← List.singleton_append, ← FreeGroup.mul_mk, _root_.map_mul, ih]
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, mk_blk]
    congr 1
    obtain ⟨w, b⟩ := p
    cases b
    · rw [show FreeGroup.mk [(w, false)] = (FreeGroup.of w)⁻¹ by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev], _root_.map_inv]
      rfl
    · rfl

variable {x β}

private theorem blk_ne_nil (hβ : β ≠ 0) (p : X × Bool) : blk x β p ≠ [] := by
  unfold blk
  split_ifs with h1 h2
  · simp [powList, Int.natAbs_eq_zero, hβ]
  · simp [powList, Int.natAbs_eq_zero, hβ]
  · exact List.cons_ne_nil _ _

private theorem blk_x (p : X × Bool) (hp : p.1 = x) :
    blk x β p = List.replicate β.natAbs (none, decide (0 < (if p.2 then β else -β))) := by
  have : (if p.2 then β else -β).natAbs = β.natAbs := by split_ifs <;> simp
  simp only [blk, hp, ite_true, powList, this]

private theorem blk_ne (p : X × Bool) (hp : p.1 ≠ x) : blk x β p = [(some p.1, p.2)] := by
  simp [blk, hp]

private def sgn (β : ℤ) (b : Bool) : Bool := decide (0 < (if b then β else -β))

private theorem sgn_injective (hβ : β ≠ 0) : Function.Injective (sgn β) := by
  intro b c h
  cases b <;> cases c <;> simp_all [sgn] <;> omega

private theorem blk_x' (p : X × Bool) (hp : p.1 = x) :
    blk x β p = List.replicate β.natAbs (none, sgn β p.2) := blk_x p hp

private theorem head_blk (hβ : β ≠ 0) (p : X × Bool) :
    (blk x β p).head? = some (if p.1 = x then (none, sgn β p.2) else (some p.1, p.2)) := by
  by_cases hp : p.1 = x
  · rw [blk_x' p hp]
    simp only [hp, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, β.natAbs = k + 1 := ⟨β.natAbs - 1, by omega⟩
    rw [hk, List.replicate_succ]
    rfl
  · rw [blk_ne p hp]
    simp only [hp, ↓reduceIte]
    rfl

private theorem last_blk (hβ : β ≠ 0) (p : X × Bool) :
    (blk x β p).getLast? = some (if p.1 = x then (none, sgn β p.2) else (some p.1, p.2)) := by
  by_cases hp : p.1 = x
  · rw [blk_x' p hp]
    simp only [hp, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, β.natAbs = k + 1 := ⟨β.natAbs - 1, by omega⟩
    rw [hk, List.getLast?_replicate]
    simp
  · rw [blk_ne p hp]
    simp only [hp, ↓reduceIte]
    rfl

private theorem isReduced_blk (p : X × Bool) : FreeGroup.IsReduced (blk x β p) := by
  by_cases hp : p.1 = x
  · rw [blk_x' p hp]
    exact List.isChain_replicate_of_rel _ (fun _ => rfl)
  · rw [blk_ne p hp]
    exact FreeGroup.IsReduced.singleton

private theorem junction (hβ : β ≠ 0) (p q : X × Bool) (h : p.1 = q.1 → p.2 = q.2) :
    ∀ a ∈ (blk x β p).getLast?, ∀ b ∈ (blk x β q).head?, a.1 = b.1 → a.2 = b.2 := by
  intro a ha b hb hab
  rw [last_blk hβ, Option.mem_def, Option.some.injEq] at ha
  rw [head_blk hβ, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  by_cases hp : p.1 = x <;> by_cases hq : q.1 = x
  · simp only [hp, hq, ite_true] at hab ⊢
    rw [h (hp.trans hq.symm)]
  · simp [hp, hq] at hab
  · simp [hp, hq] at hab
  · simp only [hp, hq, ite_false, Option.some.injEq] at hab ⊢
    exact h hab

private theorem head_flatMap (hβ : β ≠ 0) (q : X × Bool) (L : List (X × Bool)) :
    ((q :: L).flatMap (blk x β)).head? = (blk x β q).head? := by
  rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (blk_ne_nil hβ q)]

private theorem isReduced_flatMap (hβ : β ≠ 0) (L : List (X × Bool)) (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.flatMap (blk x β)) := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons p L ih =>
    have hL' : FreeGroup.IsReduced L := hL.tail
    rw [List.flatMap_cons]
    unfold FreeGroup.IsReduced
    rw [List.isChain_append]
    refine ⟨isReduced_blk p, ih hL', fun a ha b hb => ?_⟩
    rcases L with _ | ⟨q, L⟩
    · simp at hb
    · rw [head_flatMap hβ] at hb
      exact junction hβ p q ((FreeGroup.isReduced_cons_cons.mp hL).1) a ha b hb

private theorem last_flatMap (hβ : β ≠ 0) (L : List (X × Bool)) (hL : L ≠ []) :
    (L.flatMap (blk x β)).getLast? = (blk x β (L.getLast hL)).getLast? := by
  induction L with
  | nil => exact absurd rfl hL
  | cons p L ih =>
    rcases L with _ | ⟨q, L⟩
    · simp
    · rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _
        (by rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil (blk_ne_nil hβ q) _),
        ih (List.cons_ne_nil _ _)]
      simp

private theorem isCyclicallyReduced_flatMap (hβ : β ≠ 0) (L : List (X × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) :
    FreeGroup.IsCyclicallyReduced (L.flatMap (blk x β)) := by
  refine ⟨isReduced_flatMap hβ L hL.isReduced, fun a ha b hb => ?_⟩
  rcases L with _ | ⟨q, L'⟩
  · simp at ha
  · rw [last_flatMap hβ _ (List.cons_ne_nil _ _)] at ha
    rw [head_flatMap hβ] at hb
    refine junction hβ _ q (fun h => hL.2 _ ?_ q (by simp) h) a ha b hb
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    rfl

private theorem blk_eq_of_append (hβ : β ≠ 0) (p q : X × Bool) (s s' : List (Option X × Bool))
    (h : blk x β p ++ s = blk x β q ++ s') : p = q := by
  have h1 : (blk x β p ++ s).head? = (blk x β q ++ s').head? := by rw [h]
  rw [List.head?_append_of_ne_nil _ (blk_ne_nil hβ p),
    List.head?_append_of_ne_nil _ (blk_ne_nil hβ q), head_blk hβ, head_blk hβ,
    Option.some.injEq] at h1
  obtain ⟨w, b⟩ := p
  obtain ⟨w', b'⟩ := q
  by_cases hp : w = x <;> by_cases hq : w' = x
  · simp only [hp, hq, ite_true, Prod.mk.injEq, true_and] at h1
    rw [hp, hq, sgn_injective hβ h1]
  · simp [hp, hq] at h1
  · simp [hp, hq] at h1
  · simp only [hp, hq, ite_false, Prod.mk.injEq, Option.some.injEq] at h1
    rw [h1.1, h1.2]

private theorem flatMap_injective (hβ : β ≠ 0) :
    Function.Injective (fun L : List (X × Bool) => L.flatMap (blk x β)) := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ h
    simp only [List.flatMap_nil] at h
    rcases L₂ with _ | ⟨q, L₂⟩
    · rfl
    · rw [List.flatMap_cons] at h
      exact absurd h.symm (List.append_ne_nil_of_left_ne_nil (blk_ne_nil hβ q) _)
  | cons p L₁ ih =>
    intro L₂ h
    simp only at h
    rcases L₂ with _ | ⟨q, L₂⟩
    · rw [List.flatMap_cons, List.flatMap_nil] at h
      exact absurd h (List.append_ne_nil_of_left_ne_nil (blk_ne_nil hβ p) _)
    · rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain rfl := blk_eq_of_append hβ p q _ _ h
      rw [ih (List.append_cancel_left h)]

private theorem parse (_hβ : β ≠ 0) (L : List (X × Bool)) (A B : List (Option X × Bool))
    (hAB : A ++ B = L.flatMap (blk x β)) (hB : ∀ c ∈ B.head?, c.1 ≠ none) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ L₁.flatMap (blk x β) = A ∧ L₂.flatMap (blk x β) = B := by
  induction L generalizing A with
  | nil =>
    simp only [List.flatMap_nil, List.append_eq_nil_iff] at hAB
    exact ⟨[], [], rfl, by rw [hAB.1]; rfl, by rw [hAB.2]; rfl⟩
  | cons p L ih =>
    rcases A with _ | ⟨a, A⟩
    · exact ⟨[], p :: L, rfl, rfl, by simpa using hAB.symm⟩
    rw [List.flatMap_cons] at hAB
    rcases List.append_eq_append_iff.mp hAB with ⟨C, hC1, hC2⟩ | ⟨C, hC1, hC2⟩
    · -- `A` ends inside the block, or with it
      rcases C with _ | ⟨c, C⟩
      · simp only [List.append_nil] at hC1
        refine ⟨[p], L, rfl, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hC1],
          ?_⟩
        simpa using hC2.symm
      · exfalso
        have hpx : p.1 = x := by
          by_contra hpx
          rw [blk_ne p hpx] at hC1
          have := congrArg List.length hC1
          simp at this
        have hc : c ∈ blk x β p := by rw [hC1]; simp
        rw [blk_x' p hpx] at hc
        have hc' : c.1 = none := by rw [List.eq_of_mem_replicate hc]
        have hBh : B.head? = some c := by rw [hC2]; rfl
        exact hB c (by rw [hBh]; rfl) hc'
    · -- `A` is longer than the block
      obtain ⟨L₁, L₂, hL, h1, h2⟩ := ih C hC2.symm
      refine ⟨p :: L₁, L₂, by rw [hL]; rfl, ?_, h2⟩
      rw [List.flatMap_cons, h1, hC1]

private theorem flatMap_flatten_replicate (L : List (X × Bool)) (n : ℕ) :
    (List.flatten (List.replicate n L)).flatMap (blk x β) =
      List.flatten (List.replicate n (L.flatMap (blk x β))) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.flatMap_append, ih,
      List.replicate_succ, List.flatten_cons]

private theorem mk_flatten_replicate {α : Type*} (L : List (α × Bool)) (n : ℕ) :
    FreeGroup.mk (List.flatten (List.replicate n L)) = (FreeGroup.mk L) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

-- Preservation of non-power words under the substitution, for β ≠ 0 and cyclically reduced r
-- involving a letter other than x.
theorem psi0_not_pow (hβ : β ≠ 0) (r : FreeGroup X) (hr : IsCyclicallyReduced r.toWord)
    (hroot : ∀ (v : FreeGroup X) (k : ℕ), v ^ k = r → k ≤ 1) (hx : ∃ p ∈ r.toWord, p.1 ≠ x) :
    ∀ (v : FreeGroup (Option X)) (k : ℕ), v ^ k = psi0 x β r → k ≤ 1 := by
  classical
  intro v k hv
  by_contra hk
  push Not at hk
  obtain ⟨g, hcr, -, -, hhead⟩ := exists_conj_head_ne r hr x hx
  set r' := g * r * g⁻¹ with hr'
  set v' := psi0 x β g * v * (psi0 x β g)⁻¹
  have hv' : v' ^ k = psi0 x β r' := by
    rw [conj_pow, hv, hr', _root_.map_mul, _root_.map_mul, _root_.map_inv]
  set L := r'.toWord with hLdef
  have hW : (psi0 x β r').toWord = L.flatMap (blk x β) := by
    rw [← FreeGroup.mk_toWord (x := r'), psi0_mk, FreeGroup.toWord_mk,
      (isReduced_flatMap hβ _ hcr.isReduced).reduce_eq]
  have hWc := isCyclicallyReduced_flatMap (x := x) hβ L hcr
  set V := v'.toWord
  set C := FreeGroup.reduceCyclically.conjugator V
  set R := FreeGroup.reduceCyclically V
  have hpow : L.flatMap (blk x β) =
      C ++ List.flatten (List.replicate k R) ++ FreeGroup.invRev C := by
    rw [← hW, ← hv', FreeGroup.toWord_pow, FreeGroup.reduceCyclically.reduce_flatten_replicate
      FreeGroup.isReduced_toWord]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    rfl
  -- the conjugator is empty
  have hC : C = [] := by
    rcases hCc : C with _ | ⟨c, C'⟩
    · rfl
    · exfalso
      rw [hCc] at hpow
      have h1 : (L.flatMap (blk x β)).head? = some c := by rw [hpow]; rfl
      have h2 : (L.flatMap (blk x β)).getLast? = some (c.1, !c.2) := by
        rw [hpow, FreeGroup.invRev, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      have := hWc.2 (c.1, !c.2) (by rw [h2]; rfl) c (by rw [h1]; rfl) rfl
      cases hc2 : c.2 <;> simp [hc2] at this
  rw [hC, List.nil_append, FreeGroup.invRev, List.map_nil, List.reverse_nil, List.append_nil]
    at hpow
  -- the head of the image is a `some` letter
  obtain ⟨q, hq, hqx⟩ := hhead
  have hLne : L ≠ [] := by
    intro h
    rw [h] at hq
    simp at hq
  obtain ⟨L', hL'⟩ : ∃ L', L = q :: L' := by
    rcases hL : L with _ | ⟨q', L'⟩
    · exact absurd hL hLne
    · rw [hL] at hq
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      exact ⟨L', by rw [hq]⟩
  have hWhead : (L.flatMap (blk x β)).head? = some (some q.1, q.2) := by
    rw [hL', head_flatMap hβ, blk_ne q hqx]
    rfl
  have hRne : R ≠ [] := by
    intro h
    rw [h] at hpow
    simp only [List.flatten_replicate_nil] at hpow
    rw [hpow] at hWhead
    simp at hWhead
  have hRhead : R.head? = some (some q.1, q.2) := by
    rw [hpow] at hWhead
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hRne] at hWhead
    exact hWhead
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hsplit : R ++ List.flatten (List.replicate (j + 1) R) = L.flatMap (blk x β) := by
    rw [hpow, List.replicate_succ (n := j + 1), List.flatten_cons]
  obtain ⟨L₁, L₂, hL, h1, h2⟩ := parse hβ L R _ hsplit (by
    intro c hc
    rw [List.replicate_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hRne,
      hRhead] at hc
    rw [Option.mem_def, Option.some.injEq] at hc
    rw [← hc]
    simp)
  have hL₂ : L₂ = List.flatten (List.replicate (j + 1) L₁) := by
    refine flatMap_injective (x := x) hβ ?_
    change L₂.flatMap (blk x β) = (List.flatten (List.replicate (j + 1) L₁)).flatMap (blk x β)
    rw [h2, flatMap_flatten_replicate, h1]
  have hLpow : L = List.flatten (List.replicate (j + 2) L₁) := by
    rw [hL, hL₂, List.replicate_succ (n := j + 1), List.flatten_cons]
  have hr'pow : r' = (FreeGroup.mk L₁) ^ (j + 2) := by
    rw [← mk_flatten_replicate, ← hLpow, hLdef, FreeGroup.mk_toWord]
  have := hroot (g⁻¹ * FreeGroup.mk L₁ * g) (j + 2) (by
    have hc : (g⁻¹ * FreeGroup.mk L₁ * g) ^ (j + 2) = g⁻¹ * (FreeGroup.mk L₁) ^ (j + 2) * g := by
      simpa using conj_pow (a := g⁻¹) (b := FreeGroup.mk L₁) (i := j + 2)
    rw [hc, ← hr'pow, hr']
    group)
  omega

end Blocks

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.RootLemma
