/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NielsenLengths.Reduction
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Generation by Nielsen moves and signed permutations

For a finite alphabet choose a basis of least total reduced length in the
orbit under elementary moves. Break ties by minimizing the sum of the
codes of the first halves of all oriented basis words. At a junction of
noninverse basis words at most half of each word cancels.
At an exact half the corresponding prefix has smaller code than
the prefix at the opposite end. Thus the two ends of each word together
lose strictly less than its length, so a reduced spelling of a single
letter in the chosen basis must itself have length one.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths

variable {α : Type} [DecidableEq α]

private abbrev Letters (α : Type) := List (α × Bool)

private theorem common_mk (x y : FreeGroup α) (p a b : Letters α)
    (hx : x.toWord = p ++ a) (hy : y.toWord = p ++ b) :
    x⁻¹ * y = FreeGroup.mk (FreeGroup.invRev a ++ b) := by
  have dx : x = FreeGroup.mk p * FreeGroup.mk a := by
    rw [FreeGroup.mul_mk, ← hx, FreeGroup.mk_toWord]
  have dy : y = FreeGroup.mk p * FreeGroup.mk b := by
    rw [FreeGroup.mul_mk, ← hy, FreeGroup.mk_toWord]
  rw [dx, dy, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    ← FreeGroup.mul_mk, FreeGroup.inv_mk]

private theorem common_bound (x y : FreeGroup α) (p a b : Letters α)
    (hx : x.toWord = p ++ a) (hy : y.toWord = p ++ b) :
    FreeGroup.norm (x⁻¹ * y) ≤ a.length + b.length := by
  have e := common_mk _ _ _ _ _ hx hy
  rw [e]
  simpa using FreeGroup.norm_mk_le (L₁ := FreeGroup.invRev a ++ b)

private theorem square_longer (x : FreeGroup α) (hx : x ≠ 1) :
    FreeGroup.norm x < FreeGroup.norm (x * x) := by
  let a := FreeGroup.reduceCyclically.conjugator x.toWord
  let b := FreeGroup.reduceCyclically x.toWord
  have dec : a ++ b ++ FreeGroup.invRev a = x.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _
  have bn : b ≠ [] := by
    intro h
    apply hx
    rw [← FreeGroup.mk_toWord (x := x), ← dec, h, List.append_nil, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk, mul_inv_cancel]
  have eq := FreeGroup.reduceCyclically.reduce_flatten_replicate_succ
    (FreeGroup.isReduced_toWord (x := x)) 1
  change _ = a ++ (List.replicate 2 b).flatten ++ FreeGroup.invRev a at eq
  rw [← sq, FreeGroup.norm, FreeGroup.norm, FreeGroup.toWord_pow, eq]
  have hlen := congrArg List.length dec
  simp only [List.length_append, FreeGroup.invRev_length] at hlen
  have := List.length_pos_of_ne_nil bn
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.length_append, FreeGroup.invRev_length, List.length_nil]
  omega

private theorem opposite (x : FreeGroup α) (hx : x ≠ 1) (p a b : Letters α)
    (h : x.toWord = p ++ a) (k : x⁻¹.toWord = p ++ b) :
    2 * p.length < x.toWord.length := by
  have le := common_bound _ _ _ _ _ k h
  rw [inv_inv] at le
  have lt := square_longer x hx
  have e := congrArg List.length h
  have f := congrArg List.length k
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length, List.length_append] at e f
  unfold FreeGroup.norm at le lt
  omega

variable [Fintype α]

private def digit (a : α × Bool) := (Fintype.equivFin _ a).val

private def code (w : Letters α) :=
  Nat.ofDigits (Fintype.card (α × Bool) + 2) (w.map digit)

omit [DecidableEq α] in
private theorem code_injective {u v : Letters α} (h : u.length = v.length)
    (e : code u = code v) : u = v := by
  have ok (w : Letters α) : ∀ d ∈ w.map digit, d < Fintype.card (α × Bool) + 2 := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact lt_trans ((Fintype.equivFin _ i).isLt) (by omega)
  have eq := Nat.ofDigits_inj_of_len_eq (by omega : 1 < Fintype.card (α × Bool) + 2)
    (by simpa using h : (u.map digit).length = (v.map digit).length) (ok _) (ok _) e
  exact (List.map_inj_right (f := digit) fun _ _ eh =>
    (Fintype.equivFin _).injective (Fin.ext eh)).mp eq

private def half (x : FreeGroup α) := code (x.toWord.take (x.toWord.length / 2))

private def weight (x : FreeGroup α) := half x + half x⁻¹

private def allowance (x : FreeGroup α) :=
  if x.toWord.length % 2 = 0 ∧ half x⁻¹ < half x
  then x.toWord.length / 2 - 1 else x.toWord.length / 2

private theorem allowance_sum (x : FreeGroup α) (hx : x ≠ 1) :
    allowance x + allowance x⁻¹ < x.toWord.length := by
  have hn : 0 < x.toWord.length := List.length_pos_of_ne_nil (mt FreeGroup.toWord_eq_nil_iff.mp hx)
  have distinct (even : x.toWord.length % 2 = 0) : half x ≠ half x⁻¹ := by
    intro eq
    unfold half at eq
    have e := code_injective (by simp) eq
    have s := opposite x hx _ _ _ (List.take_append_drop (x.toWord.length / 2) x.toWord).symm
      (by rw [e]; exact (List.take_append_drop _ _).symm)
    rw [List.length_take] at s
    omega
  unfold allowance
  rw [inv_inv]
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
  by_cases h : x.toWord.length % 2 = 0
  · have := distinct h
    split_ifs <;> omega
  · split_ifs <;> omega

private theorem half_replace (p q b : Letters α) (e : p.length = q.length)
    (le : p.length ≤ b.length) (y z : FreeGroup α)
    (hy : y.toWord = p ++ b) (hz : z.toWord = q ++ b) (h : weight y ≤ weight z) :
    code p ≤ code q := by
  unfold weight half at h
  simp only [hy, hz, FreeGroup.toWord_inv, FreeGroup.invRev_append, FreeGroup.invRev_length,
    List.length_append, e] at h
  have k : (b.length + q.length) / 2 ≤ (FreeGroup.invRev b).length := by
    rw [FreeGroup.invRev_length]
    omega
  rw [List.take_append_of_le_length k, List.take_append_of_le_length k] at h
  have k₁ : p.length ≤ (q.length + b.length) / 2 := by omega
  have k₂ : q.length ≤ (q.length + b.length) / 2 := by omega
  rw [List.take_append, List.take_of_length_le k₁, List.take_append,
    List.take_of_length_le k₂] at h
  simp only [code, List.map_append, Nat.ofDigits_append, List.length_map, e] at h
  unfold code
  omega

private def Optimal (x y : FreeGroup α) : Prop :=
  FreeGroup.norm y ≤ FreeGroup.norm (x⁻¹ * y) ∧
    (FreeGroup.norm y = FreeGroup.norm (x⁻¹ * y) → weight y ≤ weight (x⁻¹ * y))

private theorem shared_prefix (x y : FreeGroup α) (xy : Optimal x y) (yx : Optimal y x)
    (p a b : Letters α) (hx : x.toWord = p ++ a) (hy : y.toWord = p ++ b) :
    p.length ≤ allowance x := by
  have h₁ := xy.1.trans (common_bound _ _ _ _ _ hx hy)
  have h₂ := yx.1.trans (common_bound _ _ _ _ _ hy hx)
  unfold FreeGroup.norm at h₁ h₂
  rw [hy, List.length_append] at h₁
  rw [hx, List.length_append] at h₂
  have len := congrArg List.length hx
  rw [List.length_append] at len
  unfold allowance
  split
  · rename_i h
    by_contra! bad
    have e : p.length = a.length := by omega
    have hz : FreeGroup.norm y = FreeGroup.norm (x⁻¹ * y) := by
      refine le_antisymm xy.1 ((common_bound _ _ _ _ _ hx hy).trans ?_)
      rw [FreeGroup.norm, hy, List.length_append, e]
    have hz' : (x⁻¹ * y).toWord = FreeGroup.invRev a ++ b := by
      have f := common_mk _ _ _ _ _ hx hy
      rw [f, FreeGroup.toWord_mk]
      apply FreeGroup.reduce.red.sublist.eq_of_length
      rw [← FreeGroup.toWord_mk, ← f, ← FreeGroup.norm, ← hz, FreeGroup.norm, hy]
      simp [e]
    have hs := half_replace p (FreeGroup.invRev a) b (by simpa using e) (by omega)
      y (x⁻¹ * y) hy hz' (xy.2 hz)
    apply (not_lt_of_ge hs)
    have he : x.toWord.length / 2 = p.length := by omega
    have t := h.2
    unfold half at t
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, he, hx, FreeGroup.invRev_append,
      List.take_left, show p.length = (FreeGroup.invRev a).length by simpa using e,
      List.take_left] at t
    exact t
  · omega

omit [Fintype α] [DecidableEq α] in
private theorem strip (u v : Letters α) :
    ∃ p a b : Letters α, u = p ++ a ∧ v = p ++ b ∧
      (∀ i s t, a = i :: s → b = i :: t → False) := by
  classical
  induction u generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, by simp⟩
  | cons x u ih =>
    cases v with
    | nil => exact ⟨[], x :: u, [], rfl, rfl, by simp⟩
    | cons y v =>
      by_cases h : x = y
      · subst y
        obtain ⟨p,a,b,hu,hv,ne⟩ := ih v
        exact ⟨x :: p, a, b, by simp [hu], by simp [hv], ne⟩
      · exact ⟨[], x :: u, y :: v, rfl, rfl, fun i s t f g =>
          h ((List.cons.inj f).1.trans (List.cons.inj g).1.symm)⟩

omit [Fintype α] in
private theorem cancel_prefix (x y : FreeGroup α) :
    ∃ p a b : Letters α, x.toWord = p ++ a ∧ y.toWord = p ++ b ∧
      (x⁻¹ * y).toWord = FreeGroup.invRev a ++ b := by
  obtain ⟨p,a,b,hx,hy,ne⟩ := strip x.toWord y.toWord
  refine ⟨p, a, b, hx, hy, ?_⟩
  rw [common_mk _ _ _ _ _ hx hy, FreeGroup.toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  have ha : FreeGroup.IsReduced (FreeGroup.invRev a) := by
    have h : FreeGroup.IsReduced (p ++ a) := hx ▸ FreeGroup.isReduced_toWord
    rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev,
      FreeGroup.IsReduced.reduce_eq (L := a) h.right_of_append]
  have hb : FreeGroup.IsReduced b := by
    have h : FreeGroup.IsReduced (p ++ b) := hy ▸ FreeGroup.isReduced_toWord
    exact h.right_of_append
  cases a with
  | nil => exact hb
  | cons i a =>
    cases b with
    | nil => simpa using ha
    | cons j b =>
      rw [FreeGroup.invRev_cons] at ha ⊢
      have hj : i ≠ j := fun h => ne i a b rfl (by rw [h])
      have ok : i.1 = j.1 → (!i.2) = j.2 := by
        intro eq
        cases i with | mk x s =>
          cases j with | mk y t =>
            cases s <;> cases t <;> simp_all
      rw [List.append_assoc, show FreeGroup.invRev [i] = [(i.1, !i.2)] from rfl,
        List.singleton_append, FreeGroup.IsReduced,
        List.isChain_append_cons_cons]
      exact ⟨ha, ok, hb⟩

private def Minimal (g : MulAut (FreeGroup α)) : Prop :=
  ∀ i j : α × Bool, i.1 ≠ j.1 → Optimal (g (letter i)) (g (letter j))

omit [Fintype α] [DecidableEq α] in
private theorem letter_ne (g : MulAut (FreeGroup α)) (i : α × Bool) :
    g (letter i) ≠ 1 := by
  have h : FreeGroup.of i.1 ≠ 1 := FreeGroup.of_ne_one _
  simp only [map_ne_one_iff _ g.injective, letter]
  split <;> simp [h]

private theorem prefix_limit (g : MulAut (FreeGroup α)) (m : Minimal g)
    (i j : α × Bool) (ne : i ≠ j) (p : Letters α)
    (hi : p <+: (g (letter i)).toWord) (hj : p <+: (g (letter j)).toWord) :
    p.length ≤ allowance (g (letter i)) := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  by_cases e : i.1 = j.1
  · have eq : g (letter j) = (g (letter i))⁻¹ := by
      rw [← map_inv]
      rcases i with ⟨x,s⟩
      rcases j with ⟨y,t⟩
      cases s <;> cases t <;> simp_all [letter]
    rw [eq] at hb
    have lt := opposite _ (letter_ne g i) p a b ha.symm hb.symm
    unfold allowance
    split_ifs <;> omega
  · exact shared_prefix _ _ (m i j e) (m j i (Ne.symm e)) _ _ _ ha.symm hb.symm

private theorem survives (g : MulAut (FreeGroup α)) (m : Minimal g) (i : α × Bool)
    (w : Letters α) (h : FreeGroup.IsReduced (i :: w)) :
    ∃ q : Letters α, q <+: (g (letter i)).toWord ∧ q <+: (g (FreeGroup.mk (i :: w))).toWord ∧
      allowance (g (letter i)) < q.length ∧
      q.length + w.length ≤ (g (FreeGroup.mk (i :: w))).toWord.length := by
  induction w generalizing i with
  | nil =>
    have e : FreeGroup.mk [i] = letter i := by
      rcases i with ⟨x,s⟩
      cases s <;> rfl
    rw [e]
    have := allowance_sum _ (letter_ne g i)
    exact ⟨_, List.prefix_rfl, List.prefix_rfl, by omega, by simp⟩
  | cons j w ih =>
    obtain ⟨hij,hw⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨q,hi,hq,large,len⟩ := ih j hw
    let k := (i.1, !i.2)
    have ne : k ≠ j := by
      intro e
      have ef : k.1 = j.1 := congrArg Prod.fst e
      have eq := hij ef
      have eq' : (!i.2) = j.2 := congrArg Prod.snd e
      rw [eq] at eq'
      exact (Bool.not_eq_self _).mp eq'
    have ek : g (letter k) = (g (letter i))⁻¹ := by
      dsimp [k, letter]
      split <;> simp_all
    obtain ⟨p,a,b,ha,hb,hprod⟩ := cancel_prefix (g (letter k)) (g (FreeGroup.mk (j :: w)))
    have hp : p <+: (g (letter k)).toWord := ⟨a, ha.symm⟩
    have hp' : p <+: (g (FreeGroup.mk (j :: w))).toWord := ⟨b, hb.symm⟩
    have pq : p <+: q := by
      rcases List.prefix_or_prefix_of_prefix hp' hq with h₁|h₂
      · exact h₁
      · exact False.elim (large.not_ge (prefix_limit g m j k (Ne.symm ne) q hi (h₂.trans hp)))
    have pl := prefix_limit g m k j ne p hp (pq.trans hi)
    have pl' := prefix_limit g m j k (Ne.symm ne) p (pq.trans hi) hp
    have room := allowance_sum _ (letter_ne g i)
    have hi' : (g (letter i)).toWord = FreeGroup.invRev a ++ FreeGroup.invRev p := by
      rw [ek, FreeGroup.toWord_inv] at ha
      rw [← FreeGroup.invRev_append, ← ha, FreeGroup.invRev_invRev]
    have head : FreeGroup.mk (i :: j :: w) = letter i * FreeGroup.mk (j :: w) := by
      rcases i with ⟨x,s⟩
      cases s <;> rfl
    rw [ek, inv_inv] at hprod
    rw [head, map_mul, hprod]
    refine ⟨FreeGroup.invRev a, ⟨_,hi'.symm⟩, List.prefix_append _ _, ?_, ?_⟩
    · rw [ek] at pl
      rw [hi', List.length_append, FreeGroup.invRev_length, FreeGroup.invRev_length] at room
      rw [FreeGroup.invRev_length]
      omega
    · rw [hb, List.length_append] at len
      simp only [List.length_cons, List.length_append]
      omega

private theorem inverse_signed (g : MulAut (FreeGroup α)) (m : Minimal g) : Signed g⁻¹ := by
  intro i
  let z := g⁻¹ (FreeGroup.of i)
  have gz : g z = FreeGroup.of i := MulAut.apply_inv_self _ _ _
  have pos : z ≠ 1 := by
    intro h
    rw [h, map_one] at gz
    exact FreeGroup.one_ne_of _ gz
  have h := FreeGroup.isReduced_toWord (x := z)
  have e : g (FreeGroup.mk z.toWord) = FreeGroup.of i := by rwa [FreeGroup.mk_toWord]
  cases hw : z.toWord with
  | nil => exact False.elim (pos (FreeGroup.toWord_eq_nil_iff.mp hw))
  | cons a w =>
    rw [hw] at h e
    obtain ⟨q,_,_,lt,le⟩ := survives g m a w h
    rw [e, FreeGroup.toWord_of, List.length_singleton] at le
    have empty : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    refine ⟨a, ?_⟩
    change z = _
    rw [← FreeGroup.mk_toWord (x := z), hw]
    rcases a with ⟨j,s⟩
    cases s <;> rfl

private def cost (f : FreeGroup α → ℕ) (g : MulAut (FreeGroup α)) : ℕ :=
  ∑ i, f (g (FreeGroup.of i))

private theorem change_cost (f : FreeGroup α → ℕ) (hf : ∀ x, f x⁻¹ = f x)
    (g : MulAut (FreeGroup α)) (i j : α × Bool) (ne : i.1 ≠ j.1) :
    cost f (g * move (j.1, !j.2) i) + f (g (letter j)) =
      cost f g + f ((g (letter i))⁻¹ * g (letter j)) := by
  have rest : (∑ k ∈ Finset.univ.erase j.1, f ((g * move (j.1, !j.2) i) (FreeGroup.of k))) =
      ∑ k ∈ Finset.univ.erase j.1, f (g (FreeGroup.of k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [MulAut.mul_apply, move_other (j.1, !j.2) i k (Finset.mem_erase.mp hk).1]
  unfold cost
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j.1),
    ← Finset.sum_erase_add Finset.univ (fun k => f (g (FreeGroup.of k))) (Finset.mem_univ j.1),
    rest, MulAut.mul_apply]
  have eq := move_self (j.1, !j.2) i (Ne.symm ne)
  rcases j with ⟨b,s⟩
  cases s
  · simp only [letter, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at eq ⊢
    rw [eq, map_inv, hf, ← hf (_⁻¹ * _⁻¹), mul_inv_rev, inv_inv, inv_inv, map_mul]
    omega
  · simp only [letter, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at eq ⊢
    rw [map_inv, inv_eq_iff_eq_inv] at eq
    rw [eq, mul_inv_rev, inv_inv, map_mul, map_inv]
    omega

private theorem minimize (H : Subgroup (MulAut (FreeGroup α)))
    (moves : ∀ i j : α × Bool, i.1 ≠ j.1 → move i j ∈ H)
    (g : MulAut (FreeGroup α)) : ∃ h ∈ H, Minimal (g * h) := by
  classical
  let L := fun h => cost FreeGroup.norm (g * h)
  let S := fun h => cost weight (g * h)
  obtain ⟨a,ha,least⟩ := (measure L).wf.has_min (H : Set _) ⟨1, H.one_mem⟩
  obtain ⟨b,⟨hb,eq⟩,tie⟩ := (measure S).wf.has_min {x | x ∈ H ∧ L x = L a}
    ⟨a, ha, rfl⟩
  refine ⟨b, hb, ?_⟩
  intro i j ne
  let t := b * move (j.1, !j.2) i
  have ht : t ∈ H := H.mul_mem hb (moves _ _ (Ne.symm ne))
  have lower : L b ≤ L t := by rw [eq]; exact le_of_not_gt (least t ht)
  have side (e : L b = L t) : S b ≤ S t := le_of_not_gt (tie t ⟨ht, e.symm.trans eq⟩)
  have l := change_cost FreeGroup.norm (fun _ => FreeGroup.norm_inv_eq) (g * b) i j ne
  have s := change_cost weight (fun x => by simp [weight, add_comm]) (g * b) i j ne
  rw [mul_assoc g b] at l s
  change L t + _ = L b + _ at l
  change S t + _ = S b + _ at s
  refine ⟨by omega, fun h => ?_⟩
  have := side (by omega)
  omega

omit [Fintype α] in
/-- A subgroup of the automorphism group of a free group on a finite
alphabet is the whole group if it contains every signed permutation and
every signed Nielsen move at distinct indices. -/
theorem eq_top_of_moves [Finite α] (H : Subgroup (MulAut (FreeGroup α)))
    (signed : ∀ g, Signed g → g ∈ H)
    (moves : ∀ i j : α × Bool, i.1 ≠ j.1 → move i j ∈ H) : H = ⊤ := by
  apply top_unique
  intro g _
  let := Fintype.ofFinite α
  obtain ⟨h,hh,m⟩ := minimize H moves g
  have k := H.inv_mem (signed _ (inverse_signed _ m))
  rw [inv_inv] at k
  simpa using H.mul_mem k (H.inv_mem hh)

end MathlibExt.NielsenLengths
