/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SignedWordPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pair coding with opposite colours on inverse letters
-/

@[expose] public section

set_option autoImplicit false

namespace SignedWordSystem.PairCode

open FreeGroup

abbrev Alphabet (A : Type) := A ⊕ ((A × Bool) × (A × Bool))

variable {A : Type} {k : ℕ} (ρ : A → Fin k) (χ : Fin k → Bool)

def inv (x : A × Bool) : A × Bool := (x.1,!x.2)

def single (x : A × Bool) : Alphabet A × Bool := (.inl x.1,x.2)

def pair (x y : A × Bool) : Alphabet A × Bool :=
  if ρ x.1 < ρ y.1 then (.inr (x,y),true) else (.inr (inv y,inv x),false)

def decode (_ : ℕ → ℕ) : Alphabet A → Word A
  | .inl a => [(a,true)]
  | .inr (x,y) => [x,y]

def Link (x y : A × Bool) : Prop := ρ x.1 ≠ ρ y.1 ∧ χ (ρ x.1) = x.2 ∧ χ (ρ y.1) ≠ y.2

instance decLink (x y : A × Bool) : Decidable (Link ρ χ x y) := by unfold Link; infer_instance

theorem turn (x y : A × Bool) : Link ρ χ (inv y) (inv x) ↔ Link ρ χ x y := by
  simp only [Link, inv, Bool.eq_not_iff, Bool.ne_not]
  grind

theorem disjoint {x y z : A × Bool} (h : Link ρ χ x y) : ¬Link ρ χ y z :=
  fun g => h.2.2 g.2.1

theorem inv_pair {x y : A × Bool} (h : ρ x.1 ≠ ρ y.1) :
    invRev [pair ρ x y] = [pair ρ (inv y) (inv x)] := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [pair,invRev,inv,h,h.asymm]
  · simp [pair,invRev,inv,h,h.asymm]

theorem decode_pair (x y : A × Bool) (f : ℕ → ℕ) :
    expand (decode f) [pair ρ x y] = [x,y] := by
  unfold pair
  split <;> simp [expand,decode,orient,inv,invRev]

theorem decode_single (x : A × Bool) (f : ℕ → ℕ) : expand (decode f) [single x] = [x] := by
  obtain ⟨x,_|_⟩ := x <;> rfl

def code : Word A → Word (Alphabet A)
  | [] => []
  | [x] => [single x]
  | x :: y :: w => if Link ρ χ x y then pair ρ x y :: code w else single x :: code (y :: w)

theorem length_le (w : Word A) : (code ρ χ w).length ≤ w.length := by
  induction w using code.induct ρ χ with
  | case1 => exact le_rfl
  | case2 => exact le_rfl
  | case3 x y w h ih => rw [code,ite_eq_left h]; simp only [List.length_cons]; omega
  | case4 x y w h ih => rw [code,ite_eq_right h,List.length_cons,List.length_cons]; omega

theorem expand_code (w : Word A) (f : ℕ → ℕ) : expand (decode f) (code ρ χ w) = w := by
  induction w using code.induct ρ χ with
  | case1 => rfl
  | case2 x => exact decode_single x f
  | case3 x y w h ih =>
    rw [code,ite_eq_left h,← List.singleton_append,expand_append,decode_pair,ih]; rfl
  | case4 x y w h ih =>
    rw [code,ite_eq_right h,← List.singleton_append,expand_append,decode_single,ih]; rfl

theorem append (u v : Word A)
    (h : ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, ¬Link ρ χ a b) :
    code ρ χ (u ++ v) = code ρ χ u ++ code ρ χ v := by
  induction u using code.induct ρ χ with
  | case1 => rfl
  | case2 x =>
    cases v with
    | nil => rfl
    | cons y v => rw [List.singleton_append,code.eq_3,ite_eq_right (h x rfl y rfl)]; rfl
  | case3 x y w hxy ih =>
    rw [List.cons_append,List.cons_append,code,ite_eq_left hxy,code.eq_3 ρ χ x y w,
      ite_eq_left hxy,List.cons_append,ih]
    cases w with
    | nil => simp
    | cons => simpa using h
  | case4 x y w hxy ih =>
    rw [List.cons_append,List.cons_append,code,ite_eq_right hxy,code.eq_3 ρ χ x y w,
      ite_eq_right hxy,List.cons_append,← List.cons_append,ih]
    simpa using h

theorem left_cut (u : Word A) {x y : A × Bool} (h : Link ρ χ x y) (r : Word A) :
    code ρ χ (u ++ x :: r) = code ρ χ u ++ code ρ χ (x :: r) := by
  apply append
  intro a _ b hb
  have : b = x := by simpa using hb.symm
  subst b
  exact fun e => disjoint ρ χ e h

theorem right_cut (v : Word A) {x y : A × Bool} (h : Link ρ χ x y) :
    code ρ χ (y :: v) = single y :: code ρ χ v := by
  cases v with
  | nil => rfl
  | cons z v => rw [code,ite_eq_right (disjoint ρ χ h)]

theorem reverse (w : Word A) : code ρ χ (invRev w) = invRev (code ρ χ w) := by
  induction w using code.induct ρ χ with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y w h ih =>
    have h' := (turn ρ χ x y).mpr h
    rw [show x :: y :: w = [x,y] ++ w from rfl,invRev_append,
      show invRev [x,y] = [inv y,inv x] from rfl,left_cut ρ χ _ h',
      code.eq_3 ρ χ (inv y) (inv x) [],ite_eq_left h',List.cons_append,List.cons_append,
      List.nil_append,
      code.eq_3 ρ χ x y w,ite_eq_left h,invRev_cons,inv_pair ρ h.1,ih]
    rfl
  | case4 x y w h ih =>
    rw [invRev_cons,append,code.eq_3 ρ χ x y w,ite_eq_right h,ih,invRev_cons (a := single x)]
    · rfl
    · rw [invRev_cons]
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        show invRev [y] = [inv y] from rfl, show invRev [x] = [inv x] from rfl,
        List.head?_cons, Option.mem_some_iff]
      rintro a rfl b rfl
      exact fun e => h ((turn ρ χ _ _).mp e)

theorem junction (u v : Word A) :
    Junction decode (code ρ χ u) (code ρ χ v) (code ρ χ (u ++ v)) := by
  by_cases h : ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, ¬Link ρ χ a b
  · exact .inl (append ρ χ u v h)
  push Not at h
  obtain ⟨a,ha,b,hb,hab⟩ := h
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hb
  refine .inr ⟨code ρ χ l,single a,single b,code ρ χ r,pair ρ a b,[],
    left_cut ρ χ l hab [],right_cut ρ χ r hab,?_,by decide,fun f _ => ?_⟩
  · rw [List.append_assoc,List.singleton_append,left_cut ρ χ _ hab,code,ite_eq_left hab]
  · rw [decode_pair,show [single a,single b] = [single a] ++ [single b] from rfl,
      expand_append,decode_single,decode_single]; rfl

def packing : Packing A (Alphabet A) where
  code := code ρ χ
  decode := decode
  empty := rfl
  len := length_le ρ χ
  rev := reverse ρ χ
  atom := fun x f _ => decode_single x f
  join := junction ρ χ

theorem reduced (w : Word A) (hw : w.IsChain fun x y => x.1 ≠ y.1) :
    IsReduced (code ρ χ w) := by
  classical
  have hr : IsReduced (expand (decode id) (code ρ χ w)) := by
    rw [expand_code]
    exact hw.imp (fun _ _ h e => (h e).elim)
  apply IsReduced.of_forall_not_step
  intro z hstep
  generalize code ρ χ w = u at hr hstep
  cases hstep with
  | @not l r x b =>
    have hx : IsReduced (expand (decode id) [(x,b),(x,!b)]) := by
      rw [show l ++ (x,b) :: (x,!b) :: r = l ++ ([(x,b),(x,!b)] ++ r) from rfl,
        expand_append,expand_append] at hr
      exact hr.right_of_append.left_of_append
    let p := orient b (decode (A := A) id x)
    have hne : p ≠ [] := by
      cases x <;> cases b <;> simp [p,orient,decode,invRev]
    have hh : expand (decode id) [(x,b),(x,!b)] = p ++ invRev p := by
      cases b <;> simp [p,expand,orient]
    rw [hh] at hx
    have he := reduce_invRev_left_cancel (L := invRev p)
    rw [invRev_invRev,hx.reduce_eq] at he
    exact hne (List.append_eq_nil_iff.mp he).1

private abbrev Colour (k : ℕ) := Fin k → Bool

private def toggle (a : Fin k) : Equiv.Perm (Colour k) where
  toFun f i := if i = a then !f i else f i
  invFun f i := if i = a then !f i else f i
  left_inv f := by ext i; by_cases h : i = a <;> simp [h]
  right_inv f := by ext i; by_cases h : i = a <;> simp [h]

private theorem switch (a i : Fin k) (f : Colour k) :
    toggle a f i = if i = a then !f i else f i := rfl

private theorem price_pair (x y : A × Bool) (h : ρ x.1 ≠ ρ y.1) :
    4 * (∑ f : Colour k, (code ρ f [x,y]).length) = Fintype.card (Colour k) * 7 := by
  let g := fun f : Colour k => (code ρ f [x,y]).length
  let p := toggle (ρ x.1)
  let q := toggle (ρ y.1)
  have aux (f : Colour k) : g f + g (p f) + g (q f) + g (q (p f)) = 7 := by
    have val (f : Colour k) : g f = if f (ρ x.1) = x.2 ∧ f (ρ y.1) ≠ y.2 then 1 else 2 := by
      unfold g
      rw [code]
      split
      · rename_i hh
        rw [ite_eq_left hh.2]; rfl
      · rename_i hh
        rw [ite_eq_right (fun ha => hh ⟨h,ha⟩)]; rfl
    simp only [val, p, q, switch, ite_eq_right h, ite_eq_right h.symm]
    generalize f (ρ x.1) = a, f (ρ y.1) = b, x.2 = c, y.2 = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Colour k))) rfl (fun f _ => aux f)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Equiv.sum_comp p g, Equiv.sum_comp q g,
    show (∑ f, g (q (p f))) = ∑ f, g f from Equiv.sum_comp (p.trans q) g] at hsum
  change 4 * (∑ f, g f) = _
  omega

variable {V : Type}

private def extra : Side A V → ℕ
  | (.inl _,_) :: _ => 1
  | _ => 0

private theorem extra_le (w : Side A V) : extra w ≤ 1 := by
  unfold extra; split <;> decide

private def Tracks (w : Side A V) : Prop :=
  ∀ a b, (Sum.inl a,b) ∈ w → ∀ c, ρ a = ρ c → a = c

private theorem price_sum (w : Side A V) (σ : V → Word A) (ht : Tracks ρ w)
    (hs : (eval σ w).IsChain fun x y => x.1 ≠ y.1) :
    8 * (∑ f : Colour k, (packing ρ f).price w) ≤
      Fintype.card (Colour k) * (7 * w.length + 18 * vars w + extra w) := by
  induction w using Packing.price.induct with
  | case1 => simp [Packing.price]
  | case2 a b c d w ih =>
    change List.IsChain _ ((a,b) :: (c,d) :: eval σ w) at hs
    have h := List.isChain_cons_cons.mp hs
    have he : ρ a ≠ ρ c := fun e => h.1 (ht a b List.mem_cons_self c e)
    specialize ih (fun x y hm => ht x y (by simp [hm])) h.2.tail
    have hp := price_pair ρ (a,b) (c,d) he
    have hex := Nat.mul_le_mul_left (Fintype.card (Colour k)) (extra_le w)
    simp only [Packing.price,Finset.sum_add_distrib,packing,List.length_cons,vars,
      List.countP_cons,Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte,add_zero,extra,
      Nat.mul_add,Nat.mul_one] at ⊢
    unfold vars packing at ih
    simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at ih hex ⊢
    omega
  | case3 x w h ih =>
    have tail : (eval σ w).IsChain (fun a b => a.1 ≠ b.1) := by
      change List.IsChain _ (read σ x ++ eval σ w) at hs
      exact hs.right_of_append
    specialize ih (fun a b hm => ht a b (List.mem_cons_of_mem _ hm)) tail
    have budget : 8 * (1 + 2 * vars [x]) + extra w ≤ 7 + 18 * vars [x] + extra (x :: w) := by
      obtain ⟨a|i,b⟩ := x
      · have hw : extra w = 0 := by
          cases w with
          | nil => rfl
          | cons y w =>
            obtain ⟨c|j,d⟩ := y
            · exact (h a b c d w rfl rfl).elim
            · rfl
        rw [hw]; exact le_rfl
      · have he := extra_le w
        change 8 * (1 + 2 * 1) + extra w ≤ 7 + 18 * 1 + 0
        omega
    have hc (f : Colour k) : (packing ρ f).price (x :: w) =
        1 + 2 * vars [x] + (packing ρ f).price w := by rw [Packing.price]; exact h
    simp only [hc, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      List.length_cons,show vars (x :: w) = vars [x] + vars w from vars_append [x] w]
    have hbudget := Nat.mul_le_mul_left (Fintype.card (Colour k)) budget
    rw [Nat.mul_add, Nat.mul_left_comm _ 8] at hbudget
    simp only [Nat.mul_add,Nat.mul_one, ← Nat.mul_assoc] at ih hbudget ⊢
    omega

private theorem total_sum (S : System A V) (σ : V → Word A)
    (ht : ∀ e ∈ S, Tracks ρ e.1 ∧ Tracks ρ e.2) (hs : Separated σ S) :
    8 * (∑ f : Colour k, (packing ρ f).total S) ≤
      Fintype.card (Colour k) * (7 * size S + 18 * width S) := by
  induction S with
  | nil => simp [Packing.total]
  | cons e S ih =>
    specialize ih (fun a ha => ht a (List.mem_cons_of_mem _ ha))
      (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    obtain ⟨he,hx⟩ := hs _ List.mem_cons_self
    obtain ⟨hu,hv⟩ := ht _ List.mem_cons_self
    have ha := price_sum ρ e.1 σ hu hx
    rw [he] at hx
    have hb := price_sum ρ e.2 σ hv hx
    have hc := Nat.mul_le_mul_left (Fintype.card (Colour k)) (extra_le e.1)
    have hd := Nat.mul_le_mul_left (Fintype.card (Colour k)) (extra_le e.2)
    simp only [Packing.total,size,width,List.map_cons,List.sum_cons,List.countP_append,
      Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ, smul_eq_mul, vars,
      Nat.mul_add,Nat.mul_one] at ih ha hb hc hd ⊢
    omega

theorem choose_colouring (S : System A V) (n : ℕ) (hw : width S ≤ n)
    (hs : size S ≤ 102 * n) (σ : V → Word A) (hσ : Separated σ S) :
    ∃ (k : ℕ) (ρ : A → Fin k) (χ : Fin k → Bool), (packing ρ χ).total S ≤ 100 * n := by
  classical
  let l := S.flatMap fun e => (e.1 ++ e.2).map Prod.fst
  let j := l.length + 1
  let r : A → Fin j := fun a => ⟨l.idxOf (.inl a),Nat.lt_succ_of_le List.idxOf_le_length⟩
  have guard (e) (he : e ∈ S) : Tracks r e.1 ∧ Tracks r e.2 := by
    have ht (w : Side A V) (hw : w ⊆ e.1 ++ e.2) : Tracks r w := by
      intro a b ha c hc
      have hm : Sum.inl a ∈ l :=
        List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨_,hw ha,rfl⟩⟩
      exact Sum.inl.inj ((List.idxOf_inj hm).mp (congrArg Fin.val hc))
    exact ⟨ht _ (fun _ h => List.mem_append_left _ h),ht _ (fun _ h => List.mem_append_right _ h)⟩
  have h := total_sum r S σ guard hσ
  refine ⟨j,r,?_⟩
  by_contra! hall
  have hlo : (∑ _ : Colour j, (100 * n + 1)) ≤ ∑ f : Colour j, (packing r f).total S :=
    Finset.sum_le_sum fun f _ => hall f
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hlo
  have hhi := Nat.mul_le_mul_left (Fintype.card (Colour j))
    (show 7 * size S + 18 * width S ≤ 8 * (100 * n) by omega)
  have hp : 0 < Fintype.card (Colour j) := Fintype.card_pos
  rw [Nat.mul_add,Nat.mul_one] at hlo
  rw [Nat.mul_left_comm] at hhi
  exact (h.trans hhi).not_gt (by omega)

end SignedWordSystem.PairCode
