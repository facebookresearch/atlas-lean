/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-! # Total descents over all parking functions
-/
/-! ## Helpers for the Pollak circle argument and descent counting -/

/-- Circle embedding of a preference function. -/
private def emb (n : ℕ) (f : Fin n → Fin n) : Fin n → ZMod (n + 1) :=
  fun i => ((f i).val : ZMod (n + 1))

/-- Simultaneous rotation of all preferences on the circle. -/
private def shift (n : ℕ) (a : Fin n → ZMod (n + 1)) (c : ZMod (n + 1)) :
    Fin n → ZMod (n + 1) :=
  fun i => a i + c

private def pfSet (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (IsParkingFunction n)

private theorem mem_pfSet (n : ℕ) (f : Fin n → Fin n) :
    f ∈ pfSet n ↔ IsParkingFunction n f := by
  unfold pfSet
  simp

/-- For a preference function `f` and a car `i`, the representative of the circle point
`emb n f i` is `f i`. -/
private theorem val_emb (n : ℕ) (f : Fin n → Fin n) (i : Fin n) :
    (emb n f i).val = (f i).val :=
  ZMod.val_natCast_of_lt (by omega)

private theorem emb_injective (n : ℕ) : Function.Injective (emb n) := fun f g h =>
  funext fun i => Fin.ext (by rw [← val_emb, h, val_emb])

/-- Let `u` be a vector of `n` points of the circle `ZMod (n + 1)` and let `d` be a nonzero
rotation. If at most `n - d.val` coordinates of `u` have representative at least `d.val`, then
rotating every coordinate back by `d` strictly increases the total of the representatives;
otherwise it strictly decreases that total. -/
private theorem card_le_and_sum_lt_or (n : ℕ) (u : Fin n → ZMod (n + 1)) (d : ZMod (n + 1))
    (hd : d ≠ 0) :
    (Finset.univ.filter (fun i => d.val ≤ (u i).val)).card ≤ n - d.val ∧
        ∑ i, (u i).val < ∑ i, (u i - d).val ∨
      n - d.val < (Finset.univ.filter (fun i => d.val ≤ (u i).val)).card ∧
        ∑ i, (u i - d).val < ∑ i, (u i).val := by
  have hterm : ∀ i, (u i - d).val + d.val
      = (u i).val + if d.val ≤ (u i).val then 0 else n + 1 := by
    intro i
    have hlt := ZMod.val_lt (u i - d)
    rcases lt_or_ge ((u i - d).val + d.val) (n + 1) with h | h
    · have hv := ZMod.val_add_of_lt h
      rw [sub_add_cancel] at hv
      split_ifs <;> omega
    · have hv := ZMod.val_add_val_of_le h
      rw [sub_add_cancel] at hv
      split_ifs <;> omega
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun i _ => hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_zero, zero_add, mul_one] at hsum
  rw [Nat.mul_comm n] at hsum
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => d.val ≤ (u i).val)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hpos := ZMod.val_pos.mpr hd
  have hlt := ZMod.val_lt d
  rcases le_or_gt d.val (Finset.univ.filter (fun i => ¬ d.val ≤ (u i).val)).card with h | h
  · have hmul := Nat.mul_le_mul_right n h
    omega
  · have hmul := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at hmul
    omega

-- Pollak's circle lemma, existence half (the combinatorial core)
private theorem pollak_exists (n : ℕ) (a : Fin n → ZMod (n + 1)) :
    ∃ c : ZMod (n + 1), ∃ f : Fin n → Fin n,
      IsParkingFunction n f ∧ shift n a c = emb n f := by
  obtain ⟨c, hc⟩ := Finite.exists_min fun c => ∑ i, (a i + c).val
  -- minimality of `c` bounds the number of points at or after each spot `k ≠ 0`
  have hcard : ∀ k : ℕ, 0 < k → k ≤ n →
      (Finset.univ.filter (fun i => k ≤ (a i + c).val)).card ≤ n - k := by
    intro k hk hkn
    have hv : (k : ZMod (n + 1)).val = k := ZMod.val_natCast_of_lt (by omega)
    have h := card_le_and_sum_lt_or n (fun i => a i + c) k (ZMod.val_pos.mp (by omega))
    have hmin := hc (c - k)
    simp only [hv, add_sub_assoc] at h hmin
    omega
  have hlt : ∀ i, (a i + c).val < n := by
    intro i
    have h := hcard n i.pos le_rfl
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact not_le.mp (h (Finset.mem_univ i))
  refine ⟨c, fun i => ⟨_, hlt i⟩, fun k => ?_, funext fun i => (ZMod.natCast_zmod_val _).symm⟩
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · exact (Finset.card_le_univ _).trans (by simp [hk])
  · exact hcard k hk k.isLt.le

-- Pollak's circle lemma, uniqueness half
private theorem pollak_unique (n : ℕ) (a : Fin n → ZMod (n + 1))
    (c₁ c₂ : ZMod (n + 1)) (f₁ f₂ : Fin n → Fin n)
    (h₁ : IsParkingFunction n f₁) (h₂ : IsParkingFunction n f₂)
    (e₁ : shift n a c₁ = emb n f₁) (e₂ : shift n a c₂ = emb n f₂) :
    c₁ = c₂ := by
  have key : ∀ (c c' : ZMod (n + 1)) (f f' : Fin n → Fin n), IsParkingFunction n f →
      shift n a c = emb n f → shift n a c' = emb n f' → c ≠ c' →
      ∑ i, (f i).val < ∑ i, (f' i).val := by
    intro c c' f f' hf e e' hne
    have hle : (Finset.univ.filter (fun i => (c - c').val ≤ (f i).val)).card
        ≤ n - (c - c').val := by
      rcases lt_or_ge (c - c').val n with h | h
      · exact hf ⟨_, h⟩
      · rw [Finset.filter_false_of_mem fun i _ => by omega]
        exact Nat.zero_le _
    have hrot : ∀ i, emb n f i - (c - c') = emb n f' i := by
      intro i
      rw [← e, ← e']
      change a i + c - (c - c') = a i + c'
      abel
    have h := card_le_and_sum_lt_or n (emb n f) (c - c') (sub_ne_zero.mpr hne)
    simp only [hrot, val_emb] at h
    omega
  by_contra hne
  exact lt_asymm (key c₁ c₂ f₁ f₂ h₁ e₁ e₂ hne) (key c₂ c₁ f₂ f₁ h₂ e₂ e₁ (Ne.symm hne))

/-- For a decidable predicate `P` on circle preference vectors that is invariant under rotation
(`P (shift n a c) ↔ P a` for all `a` and `c`), the vectors satisfying `P` number `n + 1` times
the parking functions `f` with `P (emb n f)`. -/
private theorem card_filter_rotInv (n : ℕ)
    (P : (Fin n → ZMod (n + 1)) → Prop) [DecidablePred P]
    (hP : ∀ a c, P (shift n a c) ↔ P a) :
    (Finset.univ.filter P).card
      = ((pfSet n).filter (fun f => P (emb n f))).card * (n + 1) := by
  choose c f hf using pollak_exists n
  let e : ↥(Finset.univ.filter P) ≃
      (↥((pfSet n).filter (fun f => P (emb n f))) × ZMod (n + 1)) :=
    { toFun := fun a => (⟨f a.1, Finset.mem_filter.mpr ⟨(mem_pfSet n _).mpr (hf a.1).1, by
          rw [← (hf a.1).2, hP]
          exact (Finset.mem_filter.mp a.2).2⟩⟩, c a.1)
      invFun := fun p => ⟨shift n (emb n p.1.1) (-p.2), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hP _ _).mpr (Finset.mem_filter.mp p.1.2).2⟩⟩
      left_inv := by
        rintro ⟨a, ha⟩
        refine Subtype.ext ?_
        change shift n (emb n (f a)) (-(c a)) = a
        rw [← (hf a).2]
        funext i
        change (a i + c a) + -(c a) = a i
        abel
      right_inv := by
        rintro ⟨g, d⟩
        set X : Fin n → ZMod (n + 1) := shift n (emb n g.1) (-d) with hX
        have hgood : shift n X d = emb n g.1 := by
          rw [hX]
          funext i
          change ((emb n g.1 i + -d) + d) = emb n g.1 i
          abel
        have huniq : d = c X :=
          pollak_unique n X d (c X) g.1 (f X)
            ((mem_pfSet n _).mp (Finset.mem_filter.mp g.2).1) (hf X).1 hgood (hf X).2
        have hembeq : emb n (f X) = emb n g.1 := by
          rw [← (hf X).2, ← huniq]
          exact hgood
        have hfeq : f X = g.1 := emb_injective n hembeq
        refine Prod.ext ?_ ?_
        · exact Subtype.ext hfeq
        · exact huniq.symm }
  have hcongr := Fintype.card_congr e
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, ZMod.card] at hcongr

/-- Pollak enumeration of parking functions: for every `n`, there are `(n + 1) ^ (n - 1)` parking
functions of length `n`. -/
private theorem card_pfSet (n : ℕ) : (pfSet n).card = (n + 1) ^ (n - 1) := by
  have h := card_filter_rotInv n (fun _ => True) (fun _ _ => Iff.rfl)
  rw [Finset.filter_true, Finset.filter_true, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at h
  refine Nat.mul_right_cancel n.succ_pos (h.symm.trans ?_)
  cases n with
  | zero => rfl
  | succ n => exact pow_succ _ _

/-- For distinct positions `a` and `b` in `Fin n`, the parking functions `f` with `f a = f b` number
`(n + 1) ^ (n - 2)`. -/
private theorem card_diag (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    ((pfSet n).filter (fun f => f a = f b)).card = (n + 1) ^ (n - 2) := by
  have h := card_filter_rotInv n (fun u => u a = u b) (fun _ c => add_left_inj c)
  simp only [← (ZMod.val_injective (n + 1)).eq_iff (a := emb n _ _), val_emb, Fin.val_inj] at h
  refine Nat.mul_right_cancel n.succ_pos (h.symm.trans ?_)
  have hval := Fin.val_ne_of_ne hab
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hab.symm
  rw [Finset.card_nbij' (t := Finset.univ) a.removeNth (fun v => a.insertNth (v j) v)]
  · simp [pow_succ]
  · simp [Set.MapsTo]
  · simp [Set.MapsTo]
  · exact fun u hu => Fin.insertNth_eq_iff.mpr ⟨(Finset.mem_filter.mp hu).2.symm, rfl⟩
  · exact fun v _ => by simp

-- permutation invariance of the predicate
private theorem isPF_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) :
    IsParkingFunction n (f ∘ σ) ↔ IsParkingFunction n f := by
  refine forall_congr' fun k => ?_
  rw [Finset.card_equiv σ (t := Finset.univ.filter (fun i => k ≤ f i)) (by simp)]

-- descent predicate for one adjacent pair
private abbrev descentPair (n : ℕ) (f : Fin n → Fin n) (p : Fin n × Fin n) : Prop :=
  p.2.1 = p.1.1 + 1 ∧ f p.1 > f p.2

private abbrev adjPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.2.1 = p.1.1 + 1)

private abbrev fiber (n : ℕ) (p : Fin n × Fin n) : Finset (Fin n → Fin n) :=
  (pfSet n).filter (fun f => descentPair n f p)

-- double counting: LHS equals sum over pairs of fiber cards
private theorem sum_eq_sum_fiber (n : ℕ) :
    (∑ f : Fin n → Fin n, if IsParkingFunction n f then
      (Finset.univ.filter
        (fun p : Fin n × Fin n => p.2.1 = p.1.1 + 1 ∧ f p.1 > f p.2)).card
      else 0)
    = ∑ p : Fin n × Fin n, (fiber n p).card := by
  rw [← Finset.sum_filter]
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := pfSet n) (t := Finset.univ) (descentPair n)

-- membership in a fiber, unfolded
private theorem mem_fiber (n : ℕ) (p : Fin n × Fin n) (f : Fin n → Fin n) :
    f ∈ fiber n p ↔ IsParkingFunction n f ∧ descentPair n f p := by
  simp [fiber, pfSet, Finset.mem_filter]

/-- Let `σ` be a permutation of `Fin n` and let `P` and `P'` be decidable predicates on
preference functions with `P' (f ∘ σ) ↔ P f` for every `f`. Then precomposition with `σ`
matches the parking functions satisfying `P` with those satisfying `P'`, so the two sets have
the same cardinality. -/
private theorem card_filter_pfSet_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (P P' : (Fin n → Fin n) → Prop) [DecidablePred P] [DecidablePred P']
    (h : ∀ f, P' (f ∘ σ) ↔ P f) :
    ((pfSet n).filter P).card = ((pfSet n).filter P').card := by
  apply Finset.card_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n)))
  intro f
  change f ∈ (pfSet n).filter P ↔ f ∘ σ ∈ (pfSet n).filter P'
  simp [mem_pfSet, isPF_comp_perm, h]

-- precomposition transfers one fiber to another
private theorem fiber_card_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (a b : Fin n × Fin n)
    (h0 : σ a.1 = b.1) (h1 : σ a.2 = b.2)
    (hadj : a.2.1 = a.1.1 + 1) (hadjB : b.2.1 = b.1.1 + 1) :
    (fiber n b).card = (fiber n a).card := by
  apply card_filter_pfSet_comp_perm n σ
  intro f
  change a.2.1 = a.1.1 + 1 ∧ f (σ a.1) > f (σ a.2) ↔ descentPair n f b
  rw [h0, h1]
  exact ⟨fun hf => ⟨hadjB, hf.2⟩, fun hf => ⟨hadj, hf.2⟩⟩

-- all adjacent positions carry the same descent count
private theorem fiber_eq_of_adj (n : ℕ) (hn : 2 ≤ n) (p : Fin n × Fin n)
    (hadj : p.2.1 = p.1.1 + 1) :
    (fiber n p).card =
      (fiber n ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))).card := by
  have h0 : (0 : ℕ) < n := by omega
  have h1 : (1 : ℕ) < n := by omega
  have hzo : (⟨0, h0⟩ : Fin n) ≠ (⟨1, h1⟩ : Fin n) :=
    Fin.ne_of_val_ne (by simp)
  have hz2 : (⟨0, h0⟩ : Fin n) ≠ p.2 := Fin.ne_of_val_ne (by simp; omega)
  have h21 : p.2 ≠ p.1 := Fin.ne_of_val_ne (by omega)
  have h01 : (⟨1, h1⟩ : Fin n) ≠ (⟨0, h0⟩ : Fin n) := Ne.symm hzo
  let s2 : Equiv.Perm (Fin n) := Equiv.swap (⟨1, h1⟩ : Fin n) p.2
  let s1 : Equiv.Perm (Fin n) := Equiv.swap (⟨0, h0⟩ : Fin n) p.1
  let σ : Equiv.Perm (Fin n) := s2.trans s1
  have hs2z : s2 (⟨0, h0⟩ : Fin n) = (⟨0, h0⟩ : Fin n) :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm h01) hz2
  have hs1p : s1 p.2 = p.2 :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hz2) h21
  have hs1z : s1 (⟨0, h0⟩ : Fin n) = p.1 := Equiv.swap_apply_left _ _
  have hs2o : s2 (⟨1, h1⟩ : Fin n) = p.2 := Equiv.swap_apply_left _ _
  have hσ0 : σ (⟨0, h0⟩ : Fin n) = p.1 := by
    change s1 (s2 _) = _
    rw [hs2z, hs1z]
  have hσ1 : σ (⟨1, h1⟩ : Fin n) = p.2 := by
    change s1 (s2 _) = _
    rw [hs2o, hs1p]
  exact fiber_card_comp_perm n σ _ _ hσ0 hσ1 rfl hadj

-- the adjacent pairs are exactly n - 1 in number
private theorem card_adjPairs (n : ℕ) : (adjPairs n).card = n - 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : adjPairs (n + 1) = Finset.univ.image fun i : Fin n => (i.castSucc, i.succ) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨⟨a, by omega⟩, Prod.ext rfl (Fin.ext h.symm)⟩
      · rintro ⟨i, hi⟩
        cases hi
        rfl
    rw [h, Finset.card_image_of_injective _ fun i j hij =>
      Fin.succ_injective n (congrArg Prod.snd hij), Finset.card_fin, Nat.add_sub_cancel]

-- swapping two positions exchanges strict comparisons
private theorem card_swap_lt_gt (n : ℕ) (a b : Fin n) :
    ((pfSet n).filter (fun f => f a < f b)).card
      = ((pfSet n).filter (fun f => f a > f b)).card := by
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  have es0 : s a = b := Equiv.swap_apply_left a b
  have es1 : s b = a := Equiv.swap_apply_right a b
  apply card_filter_pfSet_comp_perm n s
  intro f
  change f (s a) > f (s b) ↔ f a < f b
  rw [es0, es1]

-- trichotomy partition of parking functions at two positions
private theorem card_partition (n : ℕ) (a b : Fin n) :
    (pfSet n).card
      = ((pfSet n).filter (fun f => f a < f b)).card
      + ((pfSet n).filter (fun f => f a = f b)).card
      + ((pfSet n).filter (fun f => f a > f b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  grind

-- arithmetic: twice C(n,2) is n * (n - 1)
private theorem two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))

-- the base fiber is the strict-descent set at (0, 1)
private theorem fiber_base_eq_Gt (n : ℕ) (hn : 2 ≤ n) :
    fiber n ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))
    = (pfSet n).filter
      (fun f => f (⟨0, by omega⟩ : Fin n) > f (⟨1, by omega⟩ : Fin n)) := by
  ext f
  constructor
  · intro h
    rw [mem_fiber] at h
    obtain ⟨hmem, -, hdesc⟩ := h
    rw [Finset.mem_filter]
    exact ⟨(mem_pfSet n f).mpr hmem, hdesc⟩
  · intro h
    rw [Finset.mem_filter] at h
    obtain ⟨hmem, hdesc⟩ := h
    rw [mem_fiber]
    exact ⟨(mem_pfSet n f).mp hmem, rfl, hdesc⟩

-- main count for n ≥ 2: LHS equals (n - 1) times the base fiber
private theorem lhs_eq_pred_mul (n : ℕ) (hn : 2 ≤ n) :
    (∑ f : Fin n → Fin n, if IsParkingFunction n f then
      (Finset.univ.filter
        (fun p : Fin n × Fin n => p.2.1 = p.1.1 + 1 ∧ f p.1 > f p.2)).card
      else 0)
    = (n - 1)
      * (fiber n ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))).card := by
  rw [sum_eq_sum_fiber]
  have hfib0 : ∀ p : Fin n × Fin n, p ∉ adjPairs n → (fiber n p).card = 0 := by
    intro p hp
    change ((pfSet n).filter (fun f => descentPair n f p)).card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨-, hdesc⟩ := hf
    rw [Finset.mem_filter] at hp
    simp only [Finset.mem_univ, true_and] at hp
    exact hp hdesc.1
  have hsum : (∑ p ∈ adjPairs n, (fiber n p).card)
      = (∑ p : Fin n × Fin n, (fiber n p).card) :=
    Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => hfib0 p hp)
  rw [← hsum]
  have hconst : ∀ p ∈ adjPairs n,
      (fiber n p).card
        = (fiber n ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))).card := by
    intro p hp
    simp only [adjPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact fiber_eq_of_adj n hn p hp
  rw [Finset.sum_eq_card_nsmul hconst, card_adjPairs, smul_eq_mul]

private theorem total_descents_aux (n : ℕ) (hn : 2 ≤ n) :
    (∑ f : Fin n → Fin n, if IsParkingFunction n f then
      (Finset.univ.filter
        (fun p : Fin n × Fin n => p.2.1 = p.1.1 + 1 ∧ f p.1 > f p.2)).card
      else 0)
    = Nat.choose n 2 * (n + 1) ^ (n - 2) := by
  set L := ((pfSet n).filter
    (fun f => f (⟨0, by omega⟩ : Fin n) < f (⟨1, by omega⟩ : Fin n))).card with hL
  set E := ((pfSet n).filter
    (fun f => f (⟨0, by omega⟩ : Fin n) = f (⟨1, by omega⟩ : Fin n))).card with hEdef
  set G := ((pfSet n).filter
    (fun f => f (⟨0, by omega⟩ : Fin n) > f (⟨1, by omega⟩ : Fin n))).card with hGdef
  set X : ℕ := (n + 1) ^ (n - 2) with hX
  have hLG : L = G := card_swap_lt_gt n _ _
  have hpart : (pfSet n).card = L + E + G := card_partition n _ _
  have hTot : (pfSet n).card = (n + 1) ^ (n - 1) := card_pfSet n
  have hE : E = X := card_diag n _ _ (by simp)
  have hpow : (n + 1) ^ (n - 1) = n * X + X := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h1, pow_succ', ← hX]
    ring
  have hG2 : 2 * G = n * X := by omega
  have h2C := two_mul_choose_two n
  rw [lhs_eq_pred_mul n hn, fiber_base_eq_Gt n hn, ← hGdef]
  have e1 : 2 * ((n - 1) * G) = (n - 1) * (2 * G) := by ring
  have e1b : (n - 1) * (2 * G) = (n - 1) * (n * X) := by rw [hG2]
  have e2 : (n - 1) * (n * X) = 2 * (Nat.choose n 2 * X) := by
    calc (n - 1) * (n * X) = (n * (n - 1)) * X := by ring
    _ = (2 * Nat.choose n 2) * X := by rw [h2C]
    _ = 2 * (Nat.choose n 2 * X) := by ring
  have h2 : 2 * ((n - 1) * G) = 2 * (Nat.choose n 2 * X) := by
    rw [e1, e1b, e2]
  omega

/--
**Total number of descents over parking functions.** Let $n$ be a natural number. A descent of
a function $f \colon \{0, \dots, n-1\} \to \{0, \dots, n-1\}$ is an index $i$ with $i + 1 < n$
and $f(i) > f(i+1)$. Summed over all parking functions
$f \colon \{0, \dots, n-1\} \to \{0, \dots, n-1\}$ of length $n$, the number of descents is
$\binom{n}{2} (n+1)^{n-2}$, which is $0$ for $n < 2$.

Parking functions are taken in threshold form: for each $k < n$, at most $n - k$ of the values
$f(i)$ are at least $k$. This is equivalent to the source's sorted-preference formulation.

Proves `Wanted` entry `total_descents_over_parking_functions`.

Source: Paul R. F. Schumacher, "Descents in Parking Functions," Journal of
Integer Sequences 21 (2018), Article 18.2.3, Theorem (label `thm:descount`),
line 180,
https://cs.uwaterloo.ca/journals/JIS/VOL21/Schumacher/schu5.tex
-/
theorem total_descents_over_parking_functions (n : ℕ) :
    (∑ f : Fin n → Fin n,
      if IsParkingFunction n f
      then
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.2.1 = p.1.1 + 1 ∧ f p.1 > f p.2).card
      else 0) =
    Nat.choose n 2 * (n + 1) ^ (n - 2) := by
  obtain _ | _ | n := n
  · decide
  · decide
  · exact total_descents_aux (n + 2) (by omega)

end MetaMathlibExt
