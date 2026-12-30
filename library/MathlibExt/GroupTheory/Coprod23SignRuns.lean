/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import MathlibExt.Data.List.RunCount

/-!
# Sign runs in the free product of cyclic groups of orders two and three

The sign list of a reduced word omits the order-two factor and records the
order-three letters as `true` for the generator and `false` for its inverse.
-/

@[expose] public section

namespace Coprod23

open Monoid.CoprodI (Word of)

/-- The order-two factor is indexed by `false`, and the order-three factor by `true`. -/
def Factor : Bool → Type
  | false => Multiplicative (ZMod 2)
  | true => Multiplicative (ZMod 3)

instance (i : Bool) : Group (Factor i) := by
  cases i <;> unfold Factor <;> infer_instance

instance (i : Bool) : DecidableEq (Factor i) := by
  cases i <;> unfold Factor <;> infer_instance

/-- The stock free product of the two factors. -/
abbrev FreeProduct := Monoid.CoprodI Factor

/-- The nonidentity generator of the order-two factor. -/
def s₂ : Factor false := Multiplicative.ofAdd (1 : ZMod 2)

/-- The positive generator of the order-three factor. -/
def r₃ : Factor true := Multiplicative.ofAdd (1 : ZMod 3)

/-- The generator from the order-two factor, in the free product. -/
def s : FreeProduct := of s₂

/-- The positive generator from the order-three factor, in the free product. -/
def r : FreeProduct := of r₃

/-- A tagged letter of the free product. -/
abbrev Letter := Σ i, Factor i

/-- Ignore the order-two factor and identity letters, and record the sign of a nonidentity
order-three letter. -/
def sign : Letter → Option Bool
  | ⟨false, _⟩ => none
  | ⟨true, x⟩ => if x = 1 then none else some (decide (x = r₃))

/-- Count starts of sign runs, given the preceding sign (if any). -/
def runsFrom (previous : Option Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => (if previous = some x then 0 else 1) + runsFrom (some x) xs

/-- Count maximal nonempty constant blocks of signs. -/
abbrev runs (xs : List Bool) : ℕ := MathlibExt.Combinatorics.Tree.XBWT.runCount xs

private theorem runsFrom_some (x : Bool) (xs : List Bool) :
    1 + runsFrom (some x) xs = runs (x :: xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have h : runs (x :: y :: ys) = runs (y :: ys) + if some y = some x then 0 else 1 := rfl
    rw [h, ← ih y, runsFrom]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [Option.some.injEq, hxy, Ne.symm hxy, ite_false]
      omega

private theorem runsFrom_none (xs : List Bool) : runsFrom none xs = runs xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simpa only [runsFrom, reduceCtorEq, ite_false] using runsFrom_some x xs

/-- Number of order-three sign runs in the stock reduced word of a free-product element. -/
def ρ (u : FreeProduct) : ℕ := runs ((Word.equiv u).toList.filterMap sign)

private theorem runsFrom_le_runs (p : Option Bool) (xs : List Bool) :
    runsFrom p xs ≤ runs xs := by
  cases xs with
  | nil => exact Nat.le_refl 0
  | cons x xs =>
    rw [← runsFrom_none]
    simp only [runsFrom, reduceCtorEq, ite_false]
    split <;> omega

private theorem runsFrom_prefix (p : Option Bool) (xs ys : List Bool) :
    runsFrom p xs ≤ runsFrom p (xs ++ ys) := by
  induction xs generalizing p with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simpa only [List.cons_append, runsFrom] using
      Nat.add_le_add_left (ih (some x)) (if p = some x then 0 else 1)

private theorem runs_suffix (xs ys : List Bool) : runs ys ≤ runs (xs ++ ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : runs (xs ++ ys) ≤ runs (x :: (xs ++ ys)) := by
      cases xs ++ ys with
      | nil => exact Nat.zero_le _
      | cons y zs =>
        simp only [← runsFrom_none, runsFrom, reduceCtorEq, ite_false]
        split <;> omega
    exact ih.trans h

private theorem runsFrom_append_le (p : Option Bool) (xs ys : List Bool) :
    runsFrom p (xs ++ ys) ≤ runsFrom p xs + runs ys := by
  induction xs generalizing p with
  | nil => simpa [runsFrom] using runsFrom_le_runs p ys
  | cons x xs ih =>
    simpa only [List.cons_append, runsFrom, Nat.add_assoc] using
      Nat.add_le_add_left (ih (some x)) (if p = some x then 0 else 1)

private def listRuns (xs : List Letter) : ℕ := runs (xs.filterMap sign)

private theorem listRuns_prefix (xs ys : List Letter) : listRuns xs ≤ listRuns (xs ++ ys) := by
  simpa only [listRuns, ← runsFrom_none, List.filterMap_append] using
    runsFrom_prefix none (xs.filterMap sign) (ys.filterMap sign)

private theorem listRuns_suffix (xs ys : List Letter) : listRuns ys ≤ listRuns (xs ++ ys) := by
  simpa only [listRuns, ← runsFrom_none, List.filterMap_append] using
    runs_suffix (xs.filterMap sign) (ys.filterMap sign)

private theorem listRuns_append_le (xs ys : List Letter) :
    listRuns (xs ++ ys) ≤ listRuns xs + listRuns ys := by
  simpa only [listRuns, ← runsFrom_none, List.filterMap_append] using
    runsFrom_append_le none (xs.filterMap sign) (ys.filterMap sign)

private def evalLetters (xs : List Letter) : FreeProduct := (xs.map fun a ↦ of a.2).prod

private def Reduced (xs : List Letter) : Prop :=
  (∀ a ∈ xs, a.2 ≠ 1) ∧ List.IsChain (fun a b : Letter ↦ a.1 ≠ b.1) xs

private theorem word_eval {xs : List Letter} (h : Reduced xs) :
    (Word.equiv (evalLetters xs)).toList = xs := by
  let w : Word Factor := ⟨xs, h.1, h.2⟩
  exact congrArg Word.toList (Word.equiv.apply_symm_apply w)

private theorem rho_eval {xs : List Letter} (h : Reduced xs) :
    ρ (evalLetters xs) = listRuns xs := by
  simp only [ρ, word_eval h, listRuns]

private theorem eval_word (g : FreeProduct) : evalLetters (Word.equiv g).toList = g :=
  Word.equiv.symm_apply_apply g

private theorem eval_append (xs ys : List Letter) :
    evalLetters (xs ++ ys) = evalLetters xs * evalLetters ys := by
  simp [evalLetters]

private theorem reduced_append {xs ys : List Letter} :
    Reduced (xs ++ ys) ↔ Reduced xs ∧ Reduced ys ∧
      (∀ a ∈ xs.getLast?, ∀ b ∈ ys.head?, a.1 ≠ b.1) := by
  simp only [Reduced, List.isChain_append, List.mem_append, or_imp, forall_and]
  tauto

private theorem reduced_singleton {a : Letter} (ha : a.2 ≠ 1) : Reduced [a] := by
  simpa [Reduced] using ha

private theorem reduced_cons {a : Letter} {xs : List Letter} :
    Reduced (a :: xs) ↔ a.2 ≠ 1 ∧ Reduced xs ∧ (∀ b ∈ xs.head?, a.1 ≠ b.1) := by
  simpa [Reduced, and_assoc] using (reduced_append (xs := [a]) (ys := xs))

private theorem eval_cons (a : Letter) (xs : List Letter) :
    evalLetters (a :: xs) = of a.2 * evalLetters xs := rfl

private theorem eval_nil : evalLetters [] = 1 := rfl

private theorem eval_singleton (a : Letter) : evalLetters [a] = of a.2 := mul_one _

private theorem merge_front {i : Bool} (a b : Factor i) (w : Word Factor)
    (hw : w.fstIdx ≠ some i) (hb : b ≠ 1) :
    of a • Word.cons b w hw hb = Word.rcons ⟨a * b, w, hw⟩ := by
  have hp : Word.equivPair i (Word.cons b w hw hb) = ⟨b, w, hw⟩ := by
    apply (Word.equivPair i).symm.injective
    simp [Word.equivPair_symm, Word.rcons, hb]
  rw [Word.of_smul_def, hp]

private theorem eval_merge {i : Bool} (a b : Factor i) (ys : List Letter)
    (hy : Reduced (⟨i, b⟩ :: ys)) :
    of a * (of b * evalLetters ys) = of (a * b) * evalLetters ys := by
  obtain ⟨hb, ⟨hne, hchain⟩, hfront⟩ := reduced_cons.mp hy
  let w : Word Factor := ⟨ys, hne, hchain⟩
  have hw : w.fstIdx ≠ some i := by
    intro he
    cases h : ys.head? with
    | none => simp [Word.fstIdx, w, h] at he
    | some l =>
      have hi : l.1 = i := by simpa [Word.fstIdx, w, h] using he
      exact hfront l (by simp [h]) hi.symm
  have he := congrArg Word.prod (merge_front a b w hw hb)
  change _ = of (a * b) * w.prod
  change of a * (of b * w.prod) = _
  simpa only [Word.prod_smul, Word.prod_cons, Word.prod_rcons] using he

private theorem orderTwo_eq (a : Factor false) (h : a ≠ 1) : a = s₂ := by
  have ha : (Multiplicative.toAdd a : ZMod 2).val < 2 := ZMod.val_lt _
  have h0 : (Multiplicative.toAdd (1 : Factor false) : ZMod 2).val = 0 := by decide
  have h1 : (Multiplicative.toAdd s₂ : ZMod 2).val = 1 := by decide
  have hinj : Function.Injective (fun x : Factor false ↦ (Multiplicative.toAdd x : ZMod 2).val) :=
    (ZMod.val_injective 2).comp Multiplicative.toAdd.injective
  have hne : (Multiplicative.toAdd a : ZMod 2).val ≠ 0 := fun e ↦ h (hinj (e.trans h0.symm))
  apply hinj
  change (Multiplicative.toAdd a : ZMod 2).val = (Multiplicative.toAdd s₂ : ZMod 2).val
  omega

private theorem orderThree_cases (a : Factor true) (h : a ≠ 1) : a = r₃ ∨ a = r₃⁻¹ := by
  have ha : (Multiplicative.toAdd a : ZMod 3).val < 3 := ZMod.val_lt _
  have h0 : (Multiplicative.toAdd (1 : Factor true) : ZMod 3).val = 0 := by decide
  have h1 : (Multiplicative.toAdd r₃ : ZMod 3).val = 1 := by decide
  have h2 : (Multiplicative.toAdd (r₃⁻¹ : Factor true) : ZMod 3).val = 2 := by decide
  have hinj : Function.Injective (fun x : Factor true ↦ (Multiplicative.toAdd x : ZMod 3).val) :=
    (ZMod.val_injective 3).comp Multiplicative.toAdd.injective
  have hne : (Multiplicative.toAdd a : ZMod 3).val ≠ 0 := fun e ↦ h (hinj (e.trans h0.symm))
  rcases (show (Multiplicative.toAdd a : ZMod 3).val = 1 ∨
      (Multiplicative.toAdd a : ZMod 3).val = 2 by omega) with e | e
  · exact Or.inl (hinj (e.trans h1.symm))
  · exact Or.inr (hinj (e.trans h2.symm))

/-- A surviving order-three letter is exactly the chosen generator or its inverse. -/
theorem sign_eq_pos_or_neg (a : Factor true) (h : a ≠ 1) :
    (a = r₃ ∧ sign ⟨true, a⟩ = some true) ∨
    (a = r₃⁻¹ ∧ sign ⟨true, a⟩ = some false) := by
  rcases orderThree_cases a h with rfl | rfl
  · exact Or.inl ⟨rfl, by decide⟩
  · exact Or.inr ⟨rfl, by decide⟩

/-- A nontrivial same-factor merge can only occur in the order-three factor. The two input
signs then agree, and the merged letter has the opposite sign. -/
theorem merge_sign {i : Bool} (a b : Factor i) (ha : a ≠ 1) (hb : b ≠ 1) (hm : a * b ≠ 1) :
    ∃ e : Bool, sign ⟨i, a⟩ = some e ∧ sign ⟨i, b⟩ = some e ∧
      sign ⟨i, a * b⟩ = some (!e) := by
  cases i with
  | false =>
    rw [orderTwo_eq a ha, orderTwo_eq b hb] at hm
    exact (hm (by decide)).elim
  | true =>
    rcases orderThree_cases a ha with rfl | rfl <;>
      rcases orderThree_cases b hb with rfl | rfl
    · exact ⟨true, by decide, by decide, by decide⟩
    · exact (hm (mul_inv_cancel r₃)).elim
    · exact (hm (inv_mul_cancel r₃)).elim
    · exact ⟨false, by decide, by decide, by decide⟩

private theorem rho_mul_eval_le (xs ys : List Letter) (hx : Reduced xs) (hy : Reduced ys) :
    ρ (evalLetters xs * evalLetters ys) ≤ listRuns xs + listRuns ys + 1 := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    rw [eval_nil, one_mul, rho_eval hy]
    omega
  | append_singleton xs a ih =>
    cases ys with
    | nil =>
      rw [eval_nil, mul_one, rho_eval hx]
      omega
    | cons b ys =>
      by_cases hab : a.1 = b.1
      · obtain ⟨i, a⟩ := a
        obtain ⟨j, b⟩ := b
        change i = j at hab
        subst j
        obtain ⟨hx', ha, hleft⟩ := reduced_append.mp hx
        obtain ⟨hb, hy', hright⟩ := reduced_cons.mp hy
        have hmul : evalLetters (xs ++ [⟨i, a⟩]) * evalLetters (⟨i, b⟩ :: ys) =
            evalLetters xs * (of (a * b) * evalLetters ys) := by
          rw [eval_append, eval_singleton, eval_cons, mul_assoc, eval_merge a b ys hy]
        rw [hmul]
        have hl := listRuns_prefix xs [⟨i, a⟩]
        have hr := listRuns_suffix [⟨i, b⟩] ys
        by_cases hc : a * b = 1
        · -- An inverse pair disappears; only then can the seam move inward.
          rw [hc, of.map_one, one_mul]
          exact (ih ys hx' hy').trans (Nat.add_le_add_right (Nat.add_le_add hl hr) 1)
        · -- The merged letter still separates both surviving sides from one another.
          have hred : Reduced (xs ++ (⟨i, a * b⟩ :: ys)) := by
            refine reduced_append.mpr ⟨hx', reduced_cons.mpr ⟨hc, hy', hright⟩, ?_⟩
            intro x hxlast y hymem
            have he : ⟨i, a * b⟩ = y := by simpa using hymem
            subst y
            exact hleft x hxlast ⟨i, a⟩ (by simp)
          rw [← eval_cons (⟨i, a * b⟩ : Letter) ys, ← eval_append, rho_eval hred]
          have h₁ := listRuns_append_le xs (⟨i, a * b⟩ :: ys)
          have h₂ := listRuns_append_le [⟨i, a * b⟩] ys
          obtain ⟨e, _, _, he⟩ := merge_sign a b (ha.1 ⟨i, a⟩ (by simp)) hb hc
          have h₃ : listRuns [⟨i, a * b⟩] = 1 := by
            simp [listRuns, List.filterMap_cons, he, ← runsFrom_none, runsFrom]
          simp only [List.singleton_append] at h₂ hr
          omega
      · -- Different factors are already reduced across the seam.
        have hred : Reduced ((xs ++ [a]) ++ (b :: ys)) := by
          refine reduced_append.mpr ⟨hx, hy, ?_⟩
          simpa using hab
        rw [← eval_append, rho_eval hred]
        exact (listRuns_append_le _ _).trans (Nat.le_add_right _ 1)

/-- Multiplication can introduce at most one run beyond the sum of the input counts. -/
theorem rho_mul_le (u v : FreeProduct) : ρ (u * v) ≤ ρ u + ρ v + 1 := by
  let x := Word.equiv u
  let y := Word.equiv v
  have h := rho_mul_eval_le x.toList y.toList ⟨x.ne_one, x.chain_ne⟩ ⟨y.ne_one, y.chain_ne⟩
  change ρ (u * v) ≤ listRuns x.toList + listRuns y.toList + 1
  simpa only [x, y, eval_word] using h

private def sLetter : Letter := ⟨false, s₂⟩
private def rLetter : Letter := ⟨true, r₃⟩
private def rinvLetter : Letter := ⟨true, r₃⁻¹⟩

private theorem s₂_ne : s₂ ≠ 1 := by decide
private theorem r₃_ne : r₃ ≠ 1 := by decide

private def repeatBlock (xs : List Letter) : ℕ → List Letter
  | 0 => []
  | n + 1 => xs ++ repeatBlock xs n

private theorem repeatBlock_head {xs : List Letter} (n : ℕ) :
    (repeatBlock xs (n + 1)).head? = xs.head? := by
  cases xs with
  | nil => induction n <;> simp_all [repeatBlock]
  | cons x xs => simp [repeatBlock]

private theorem repeatBlock_eq (xs : List Letter) (n : ℕ) :
    repeatBlock xs n = (List.replicate n xs).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatBlock, List.replicate_succ, ih]

private theorem repeatBlock_reduced {xs : List Letter} (hx : Reduced xs)
    (h : ∀ a ∈ xs.getLast?, ∀ b ∈ xs.head?, a.1 ≠ b.1) (n : ℕ) :
    Reduced (repeatBlock xs n) := by
  induction n with
  | zero => simp [Reduced, repeatBlock]
  | succ n ih =>
    rw [repeatBlock]
    refine reduced_append.mpr ⟨hx, ih, ?_⟩
    cases n with
    | zero => simp [repeatBlock]
    | succ n => rw [repeatBlock_head]; exact h

private theorem eval_repeatBlock (xs : List Letter) (n : ℕ) :
    evalLetters (repeatBlock xs n) = (evalLetters xs) ^ n := by
  induction n with
  | zero => simp [repeatBlock, eval_nil]
  | succ n ih => rw [repeatBlock, eval_append, ih, pow_succ']

/-- Literal block of four letters underlying `s * r * s * r⁻¹`. -/
def alternatingBlock : List Letter := [⟨false, s₂⟩, ⟨true, r₃⟩, ⟨false, s₂⟩, ⟨true, r₃⁻¹⟩]

private theorem word_alternating_pow_aux (m : ℕ) :
    (Word.equiv ((s * r * s * r⁻¹) ^ m)).toList = repeatBlock alternatingBlock m := by
  have he : evalLetters alternatingBlock = s * r * s * r⁻¹ := by
    simp [alternatingBlock, evalLetters, s, r, mul_assoc]
  have hred : Reduced alternatingBlock := by
    simp [alternatingBlock, Reduced, s₂_ne, r₃_ne, List.isChain_cons_cons]
  rw [← he, ← eval_repeatBlock]
  apply word_eval (repeatBlock_reduced hred _ m)
  simp [alternatingBlock]

/-- The literal normal word of the alternating-sign power consists of the stated four-letter
block repeated without cancellation. -/
theorem word_alternating_pow (m : ℕ) :
    (Word.equiv ((s * r * s * r⁻¹) ^ m)).toList = (List.replicate m alternatingBlock).flatten :=
  (word_alternating_pow_aux m).trans (repeatBlock_eq _ _)

private theorem runs_alternating (m : ℕ) :
    runs ((repeatBlock alternatingBlock m).filterMap sign) = 2 * m := by
  have hsign : alternatingBlock.filterMap sign = [true, false] := by decide
  have step : ∀ n : ℕ, ∀ p : Option Bool, p ≠ some true →
      runsFrom p ((repeatBlock alternatingBlock n).filterMap sign) = 2 * n := by
    intro n
    induction n with
    | zero => simp [repeatBlock, runsFrom]
    | succ n ih =>
      intro p hp
      simp only [repeatBlock, List.filterMap_append, hsign, List.cons_append, List.nil_append,
        runsFrom, hp, ite_false, Option.some.injEq, Bool.true_eq_false]
      rw [ih (some false) (by decide)]
      omega
  exact (runsFrom_none _).symm.trans (step m none (by decide))

/-- The `m`-th power of the block `s * r * s * r⁻¹` has `2 * m` sign runs. -/
theorem rho_alternating_pow (m : ℕ) : ρ ((s * r * s * r⁻¹) ^ m) = 2 * m := by
  rw [ρ, word_alternating_pow_aux]
  exact runs_alternating m

private theorem runs_replicate_le_one (b : Bool) (n : ℕ) : runs (List.replicate n b) ≤ 1 := by
  have h : ∀ k : ℕ, runsFrom (some b) (List.replicate k b) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, runsFrom, ih]
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => simp [← runsFrom_none, List.replicate_succ, runsFrom, h]

private theorem rho_repeat_single_sign (xs : List Letter) (hred : Reduced xs)
    (hseam : ∀ a ∈ xs.getLast?, ∀ b ∈ xs.head?, a.1 ≠ b.1)
    (b : Bool) (hsign : xs.filterMap sign = [b]) (n : ℕ) :
    ρ ((evalLetters xs) ^ n) ≤ 1 := by
  have hs : (repeatBlock xs n).filterMap sign = List.replicate n b := by
    induction n with
    | zero => rfl
    | succ n ih => simp [repeatBlock, List.filterMap_append, hsign, ih, List.replicate_succ]
  rw [← eval_repeatBlock, rho_eval (repeatBlock_reduced hred hseam n), listRuns, hs]
  exact runs_replicate_le_one b n

private theorem s_sq : s * s = 1 := by
  rw [s, ← of.map_mul]
  rw [show s₂ * s₂ = 1 by decide, of.map_one]

private theorem s_inv : s⁻¹ = s := by
  calc
    s⁻¹ = s⁻¹ * (s * s) := by rw [s_sq, mul_one]
    _ = s := by simp [← mul_assoc]

private theorem rho_sr_pow (n : ℕ) : ρ ((s * r) ^ n) ≤ 1 := by
  have he : evalLetters [sLetter, rLetter] = s * r := by
    simp [evalLetters, sLetter, rLetter, s, r]
  rw [← he]
  apply rho_repeat_single_sign _ _ _ true _ n
  · simp [Reduced, sLetter, rLetter, s₂_ne, r₃_ne]
  · simp [sLetter, rLetter]
  · decide

private theorem rho_rinv_s_pow (n : ℕ) : ρ ((r⁻¹ * s) ^ n) ≤ 1 := by
  have he : evalLetters [rinvLetter, sLetter] = r⁻¹ * s := by
    simp [evalLetters, rinvLetter, sLetter, s, r]
  rw [← he]
  apply rho_repeat_single_sign _ _ _ false _ n
  · simp [Reduced, rinvLetter, sLetter, s₂_ne, r₃_ne]
  · simp [rinvLetter, sLetter]
  · decide

/-- Every integral power of `s * r` has at most one order-three sign run. -/
theorem rho_sr_zpow_le (n : ℤ) : ρ ((s * r) ^ n) ≤ 1 := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using rho_sr_pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, mul_inv_rev, s_inv]
    exact rho_rinv_s_pow (n + 1)

private theorem reduced_sLetter : Reduced [sLetter] := reduced_singleton s₂_ne

/-- Left multiplication by `s` preserves the run count. -/
theorem rho_s_mul (u : FreeProduct) : ρ (s * u) = ρ u := by
  let w := Word.equiv u
  have he : evalLetters w.toList = u := eval_word u
  have hr : Reduced w.toList := ⟨w.ne_one, w.chain_ne⟩
  rw [← he, rho_eval hr]
  cases h : w.toList with
  | nil =>
    rw [eval_nil, mul_one, ← show evalLetters [sLetter] = s from eval_singleton sLetter,
      rho_eval reduced_sLetter]
    rfl
  | cons a xs =>
    have hred : Reduced (a :: xs) := h ▸ hr
    obtain ⟨i, a⟩ := a
    cases i with
    | false =>
      obtain ⟨ha, ht, _⟩ := reduced_cons.mp hred
      have hae := orderTwo_eq a ha
      subst a
      rw [eval_cons]
      change ρ (s * (s * evalLetters xs)) = listRuns (sLetter :: xs)
      rw [← mul_assoc, s_sq, one_mul, rho_eval ht]
      rfl
    | true =>
      have ht : Reduced ([sLetter] ++ (⟨true, a⟩ :: xs)) :=
        reduced_append.mpr ⟨reduced_sLetter, hred, by simp [sLetter]⟩
      rw [← show evalLetters [sLetter] = s from eval_singleton sLetter, ← eval_append, rho_eval ht]
      rfl

/-- Right multiplication by `s` preserves the run count. -/
theorem rho_mul_s (u : FreeProduct) : ρ (u * s) = ρ u := by
  let w := Word.equiv u
  have he : evalLetters w.toList = u := eval_word u
  have hr : Reduced w.toList := ⟨w.ne_one, w.chain_ne⟩
  rw [← he, rho_eval hr]
  revert hr
  generalize w.toList = xs
  intro hr
  induction xs using List.reverseRecOn with
  | nil =>
    rw [eval_nil, one_mul, ← show evalLetters [sLetter] = s from eval_singleton sLetter,
      rho_eval reduced_sLetter]
    rfl
  | append_singleton xs a _ =>
    obtain ⟨i, a⟩ := a
    cases i with
    | false =>
      obtain ⟨ht, ha, _⟩ := reduced_append.mp hr
      have hae := orderTwo_eq a (ha.1 ⟨false, a⟩ (by simp))
      subst a
      rw [eval_append, eval_singleton]
      change ρ (evalLetters xs * s * s) = listRuns (xs ++ [sLetter])
      rw [mul_assoc, s_sq, mul_one, rho_eval ht]
      simp [listRuns, List.filterMap_append, List.filterMap_cons, sign, sLetter]
    | true =>
      have ht : Reduced ((xs ++ [⟨true, a⟩]) ++ [sLetter]) :=
        reduced_append.mpr ⟨hr, reduced_sLetter, by simp [sLetter]⟩
      rw [← show evalLetters [sLetter] = s from eval_singleton sLetter, ← eval_append, rho_eval ht]
      simp [listRuns, List.filterMap_append, List.filterMap_cons, sign, sLetter]

/-- Conjugation by the involution `s` preserves the run count. -/
theorem rho_s_conj (u : FreeProduct) : ρ (s * u * s⁻¹) = ρ u := by
  rw [s_inv, rho_mul_s, rho_s_mul]

/-- Every conjugate by `s` of an integral power of `s * r` has at most one run. -/
theorem rho_s_conj_sr_zpow_le (n : ℤ) : ρ (s * (s * r) ^ n * s⁻¹) ≤ 1 := by
  rw [rho_s_conj]
  exact rho_sr_zpow_le n

end Coprod23
