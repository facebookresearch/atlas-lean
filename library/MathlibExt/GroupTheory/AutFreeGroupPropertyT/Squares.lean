/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Checks

/-!
# Values of coefficient trees, and points that commute with signed permutations

A tree of coefficients has a value for each assignment of a real number to each class. This file
computes how the steps of `MathlibExt.GroupTheory.AutFreeGroupPropertyT.Blocks` change it. It also
shows that a point that acts on its first letters only conjugates the signed permutations that fix
these letters into signed permutations.

## Main results

* `addG_adds`: the change of the value by one inner product.
* `CTree.ev_le`: a bound for the value of a tree with non-negative coefficients.
* `conj_mem`: conjugation of a signed permutation by a point.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration
open scoped InnerProductSpace

/-! ### Arithmetic -/

/-- If the conjunction `both a b` is true, then `a` and `b` are true. -/
theorem of_both {a b : Bool} (h : both a b = true) : a = true ∧ b = true := of_boolRec h

/-- The value of `force a k` is `k a`. -/
theorem force_eq (a : ℕ) (k : ℕ → Bool) : force a k = k a := by cases a <;> rfl

/-- The value of `forceZ x k` is `k x`. -/
theorem forceZ_eq (x : ℤ) (k : ℤ → Bool) : forceZ x k = k x := by
  cases x with
  | ofNat a => exact force_eq a fun a => k (Int.ofNat a)
  | negSucc a => exact force_eq a fun a => k (Int.negSucc a)

/-- The value of `sumZ f k` is the sum of `f i` over `i < k`. -/
theorem sumZ_eq (f : ℕ → ℤ) (k : ℕ) : sumZ f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; exact add_comm (f k) (sumZ f k)

/-- The value of a tree when the class `q` has the value `φ q`: the sum of the coefficients times
the values of their classes. -/
noncomputable def CTree.ev : CTree → (ℕ → ℝ) → ℝ
  | .leaf c, φ => c * φ 0
  | .node l r, φ => l.ev (fun q => φ (2 * q)) + r.ev (fun q => φ (2 * q + 1))

/-- All leaves of the tree have depth `d`. -/
def CTree.Full : ℕ → CTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => CTree.Full d l ∧ CTree.Full d r
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False

private theorem CTree.upd_sound (T : CTree) : ∀ {d q : ℕ} {x : ℤ} {k : CTree → Bool},
    CTree.Full d T → q < 2 ^ d → T.upd q x k = true →
      ∃ T', CTree.Full d T' ∧ k T' = true ∧ ∀ φ, T'.ev φ = T.ev φ + x * φ q := by
  induction T with
  | leaf c =>
    intro d q x k hT hq h
    cases d with
    | succ d => exact hT.elim
    | zero =>
      obtain rfl : q = 0 := by simpa using hq
      replace h : forceZ (c + x) (fun c => k (.leaf c)) = true := h
      rw [forceZ_eq] at h
      exact ⟨.leaf (c + x), trivial, h, fun φ => by simp [CTree.ev, add_mul]⟩
  | node l r hl hr =>
    intro d q x k hT hq h
    cases d with
    | zero => exact hT.elim
    | succ d =>
      have hq' : q / 2 < 2 ^ d := by rw [pow_succ] at hq; omega
      cases hb : Nat.beq (Nat.mod q 2) 0 with
      | true =>
        replace h : (Bool.rec (r.upd (q / 2) x fun r => k (.node l r))
          (l.upd (q / 2) x fun l => k (.node l r)) (Nat.beq (Nat.mod q 2) 0) : Bool) = true := h
        rw [hb] at h
        obtain ⟨l', h1, h2, h3⟩ := hl hT.1 hq' h
        have he : q % 2 = 0 := Nat.eq_of_beq_eq_true hb
        refine ⟨.node l' r, ⟨h1, hT.2⟩, h2, fun φ => ?_⟩
        rw [CTree.ev, h3, CTree.ev, show 2 * (q / 2) = q by omega]
        ring
      | false =>
        replace h : (Bool.rec (r.upd (q / 2) x fun r => k (.node l r))
          (l.upd (q / 2) x fun l => k (.node l r)) (Nat.beq (Nat.mod q 2) 0) : Bool) = true := h
        rw [hb] at h
        obtain ⟨r', h1, h2, h3⟩ := hr hT.2 hq' h
        have he : q % 2 ≠ 0 := Nat.ne_of_beq_eq_false hb
        refine ⟨.node l r', ⟨hT.1, h1⟩, h2, fun φ => ?_⟩
        rw [CTree.ev, h3, CTree.ev, show 2 * (q / 2) + 1 = q by omega]
        ring

/-- The step `G` of a computation adds `δ` to the value of the tree, when the class `q` has the
value `φ q`: if `G` succeeds on a tree `T` of depth `8` with the continuation `f`, then `f` succeeds
on a tree of depth `8` whose value is that of `T` plus `δ`. -/
def Adds (φ : ℕ → ℝ) (G : CTree → (CTree → Bool) → Bool) (δ : ℝ) : Prop :=
  ∀ T f, CTree.Full 8 T → G T f = true →
    ∃ T', CTree.Full 8 T' ∧ f T' = true ∧ T'.ev φ = T.ev φ + δ

/-- The step that passes the tree on unchanged adds `0` to its value. -/
theorem adds_id (φ : ℕ → ℝ) : Adds φ (fun t f => f t) 0 :=
  fun T _ hT h => ⟨T, hT, h, (add_zero _).symm⟩

/-- If, for the same values of the classes, the step `G` adds `δ` to the value of the tree and the
step `H` adds `ε`, then `G` followed by `H` adds `δ + ε`. -/
theorem Adds.comp {φ : ℕ → ℝ} {G H : CTree → (CTree → Bool) → Bool} {δ ε : ℝ} (hG : Adds φ G δ)
    (hH : Adds φ H ε) : Adds φ (fun t f => G t fun t => H t f) (δ + ε) := by
  intro T f hT h
  obtain ⟨T', h1, h2, h3⟩ := hG T _ hT h
  obtain ⟨T'', h4, h5, h6⟩ := hH T' f h1 h2
  exact ⟨T'', h4, h5, by rw [h6, h3, add_assoc]⟩

/-- The step that adds `x` to the coefficient of the class `q % 256` adds `x * φ (q % 256)` to the
value of the tree. -/
theorem adds_upd (φ : ℕ → ℝ) (q : ℕ) (x : ℤ) :
    Adds φ (fun t f => t.upd (Nat.mod q 256) x f) (x * φ (q % 256)) := by
  intro T f hT h
  obtain ⟨T', h1, h2, h3⟩ := T.upd_sound hT (Nat.mod_lt q (by norm_num)) h
  exact ⟨T', h1, h2, h3 φ⟩

/-- The step `addT T x k` adds to the value of the tree the sum of `x` times the value of the class
of the entry `i` of the table `T`, over all `i < k`. -/
theorem addT_adds (φ : ℕ → ℝ) (T : List ℕ) (x : ℤ) (k : ℕ) :
    Adds φ (addT T x k) (∑ i ∈ Finset.range k, x * φ (item T i % 256)) := by
  induction k with
  | zero => exact adds_id φ
  | succ k ih =>
    rw [Finset.sum_range_succ, add_comm (Finset.sum _ _)]
    exact (adds_upd φ (item T k) x).comp ih

/-- All leaves of the tree `zeroT d` have depth `d`. -/
theorem zeroT_full (d : ℕ) : CTree.Full d (zeroT d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

/-- The tree `zeroT d` has the value `0`, whatever the values of the classes. -/
theorem zeroT_ev (d : ℕ) (φ : ℕ → ℝ) : (zeroT d).ev φ = 0 := by
  induction d generalizing φ with
  | zero => simp [zeroT, CTree.ev]
  | succ d ih =>
    change (zeroT d).ev _ + (zeroT d).ev _ = 0
    rw [ih, ih, add_zero]

/-- If all coefficients of a tree are non-negative and all classes have values of at most `M`, the
value of the tree is at most the sum of its coefficients times `M`. -/
theorem CTree.ev_le {T : CTree} (h : T.nonneg = true) {φ : ℕ → ℝ} {M : ℝ} (hφ : ∀ q, φ q ≤ M) :
    T.ev φ ≤ T.sum * M := by
  induction T generalizing φ with
  | leaf c =>
    cases c with
    | ofNat a =>
      have ha : (0 : ℤ) ≤ Int.ofNat a := Int.natCast_nonneg a
      exact mul_le_mul_of_nonneg_left (hφ 0) (by exact_mod_cast ha)
    | negSucc a => simp [CTree.nonneg] at h
  | node l r hl hr =>
    obtain ⟨h1, h2⟩ := of_boolRec (a := l.nonneg) (b := r.nonneg) h
    have e : (CTree.node l r).sum = l.sum + r.sum := rfl
    rw [e, Int.cast_add, add_mul]
    exact add_le_add (hl h1 fun q => hφ _) (hr h2 fun q => hφ _)

/-- The step `addG c φ ψ i j x k` adds to the value of the tree `x` times the sum, over all `r < k`,
of `mult c φ ψ r` times the value of the class of the table entry `entryT c i j r`. -/
theorem addG_adds (Φ : ℕ → ℝ) (c φ ψ i j : ℕ) (x : ℤ) (k : ℕ) : Adds Φ (addG c φ ψ i j x k)
    (x * ∑ r ∈ Finset.range k, (mult c φ ψ r : ℝ) * Φ (entryT c i j r % 256)) := by
  induction k with
  | zero => rw [Finset.sum_range_zero, mul_zero]; exact adds_id Φ
  | succ k ih =>
    intro T f hT h
    replace h : (Bool.rec
      (T.upd (Nat.mod (entryT c i j k) 256) (x * mult c φ ψ k) fun t => addG c φ ψ i j x k t f)
      (addG c φ ψ i j x k T f)
      (Int.rec (fun a => Nat.beq a 0) (fun _ => false) (mult c φ ψ k) : Bool) : Bool) = true := h
    rw [Finset.sum_range_succ, mul_add]
    cases hm : (Int.rec (fun a => Nat.beq a 0) (fun _ => false) (mult c φ ψ k) : Bool) with
    | true =>
      rw [hm] at h
      have h0 : mult c φ ψ k = 0 := by
        revert hm
        cases mult c φ ψ k with
        | ofNat a => intro hm; exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true hm)
        | negSucc a => intro hm; exact absurd hm (by simp)
      rw [h0, Int.cast_zero, zero_mul, mul_zero, add_zero]
      exact ih T f hT h
    | false =>
      rw [hm] at h
      obtain ⟨T', h1, h2, h3⟩ := ((adds_upd Φ (entryT c i j k) (x * mult c φ ψ k)).comp ih) T f hT h
      exact ⟨T', h1, h2, by rw [h3]; push_cast; ring⟩

/-! ### Points and signed permutations -/

section Group

variable {n : ℕ}

/-- The automorphism `p` moves only the first `m` generators, inside the subgroup they generate. -/
def ActsOn (m : ℕ) (p : MulAut (FreeGroup (Fin n))) : Prop :=
  (∀ i < m, p (gen n i) ∈ Subgroup.closure {x | ∃ j < m, x = gen n j}) ∧
    ∀ i, m ≤ i → p (gen n i) = gen n i

/-- The automorphism `b` fixes the first `m` generators. -/
def Fixes (m : ℕ) (b : MulAut (FreeGroup (Fin n))) : Prop := ∀ i < m, b (gen n i) = gen n i

/-- For `i : Fin n`, the element `gen n i` is the free generator `i`. -/
theorem gen_val (i : Fin n) : gen n i = .of i := by rw [gen, dite_eq_left i.2]

/-- If the signed permutation `b` fixes the first `m` generators, and the automorphism `p` moves
only these generators, inside the subgroup they generate, then `p⁻¹ * b * p` is a signed
permutation. -/
theorem conj_mem {m : ℕ} {b p : MulAut (FreeGroup (Fin n))} (hb : b ∈ signedPerm (Fin n))
    (hf : Fixes m b) (hp : ActsOn m p) : p⁻¹ * b * p ∈ signedPerm (Fin n) := by
  have hfix : ∀ x ∈ Subgroup.closure {x | ∃ j < m, x = gen n j}, b x = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hf j hj
    | one => exact map_one b
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    | inv x _ hx => rw [map_inv, hx]
  intro k
  rcases Nat.lt_or_ge k m with hk | hk
  · refine ⟨k, .inl ?_⟩
    change p⁻¹ (b (p (.of k))) = _
    rw [← gen_val, hfix _ (hp.1 k hk)]
    exact p.symm_apply_apply _
  · obtain ⟨j, hj⟩ := hb k
    refine ⟨j, ?_⟩
    have hjm : m ≤ j := by
      by_contra hjm
      have hbj := hf j (not_le.mp hjm)
      rw [gen_val] at hbj
      rcases hj with hj | hj
      · have := FreeGroup.of_injective (b.injective (hj.trans hbj.symm))
        omega
      · refine of_ne_of_inv k j (b.injective ?_)
        rw [hj, map_inv, hbj]
    have hpj : p⁻¹ (.of j) = .of j := by
      have := hp.2 j hjm
      rw [gen_val] at this
      nth_rw 1 [← this]
      exact p.symm_apply_apply _
    change p⁻¹ (b (p (.of k))) = _ ∨ p⁻¹ (b (p (.of k))) = _
    rw [← gen_val k, hp.2 k hk, gen_val]
    rcases hj with hj | hj
    · left; rw [hj, hpj]
    · right; rw [hj, map_inv, hpj]

/-- If an automorphism fixes the first `m` generators, so does its inverse. -/
theorem Fixes.inv {m : ℕ} {b : MulAut (FreeGroup (Fin n))} (h : Fixes m b) : Fixes m b⁻¹ := by
  intro i hi
  nth_rw 1 [← h i hi]
  exact b.symm_apply_apply _

/-- The generator `k` is the element of the digit `2 * k + 2`. -/
theorem gen_eq_lv {k : ℕ} : gen n k = lv n (2 * k + 2) := by
  rw [lv, ite_eq_right (by omega), ite_eq_left (by omega), show (2 * k + 2) / 2 - 1 = k by omega]

private theorem field_zero (w : ℕ) : field 4 w 0 = w % 16 := by
  change (w >>> (4 * 0)) % 2 ^ 4 = w % 16
  simp

private theorem field_succ (w j : ℕ) : field 4 w (j + 1) = field 4 (w / 16) j := by
  change (w >>> (4 * (j + 1))) % 2 ^ 4 = ((w / 16) >>> (4 * j)) % 2 ^ 4
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    show 4 * (j + 1) = 4 + 4 * j by ring, pow_add]
  norm_num

private theorem evL_mem {m : ℕ} (k : ℕ) : ∀ w < 16 ^ k, (∀ j < k, field 4 w j < 2 * m + 2) →
    evL n w ∈ Subgroup.closure {x | ∃ j < m, x = gen n j} := by
  induction k with
  | zero =>
    intro w hw _
    obtain rfl : w = 0 := by simpa using hw
    rw [evL_zero]; exact Subgroup.one_mem _
  | succ k ih =>
    intro w hw h
    rw [evL_step]
    refine Subgroup.mul_mem _ ?_ (ih _ (by rw [pow_succ] at hw; omega) fun j hj => ?_)
    · have h0 := h 0 (by omega)
      rw [field_zero] at h0
      unfold lv
      split_ifs with h1 h2
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure ⟨_, by omega, rfl⟩
      · exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, by omega, rfl⟩)
    · rw [← field_succ]; exact h (j + 1) (by omega)

variable (hn : 6 ≤ n)
include hn

/-- Let `n ≥ 6`, and let `i < 118` be a point with `bound i = 2 * m + 2` for some `m ≤ 6`. Then the
automorphism `pt n i` moves only the first `m` generators, inside the subgroup they generate. -/
theorem pt_actsOn {i m : ℕ} (hi : i < 118) (hm : bound i = 2 * m + 2) (hm' : m ≤ 6) :
    ActsOn m (pt n i) := by
  have hr := (pt_rep hn i).1
  have e1 (d : ℕ) : F i d = Bool.rec (field 16 (nth 0 ptF i) d) d (Nat.ble (bound i) d) := by
    change sub16 (nth 0 ptF (i % 118)) (bound (i % 118)) d = _
    rw [Nat.mod_eq_of_lt hi]; rfl
  have hc := allB_spec chkLetters_ok i hi
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [gen_eq_lv, hr.1 _ (by omega)]
    have h1 := allB_spec hc (2 * k + 2) (by omega)
    refine evL_mem 4 _ ?_ fun j hj => ?_
    · rw [e1]
      have : Nat.ble (bound i) (2 * k + 2) = false := by
        rw [Bool.eq_false_iff]
        intro h
        have := Nat.le_of_ble_eq_true h
        omega
      rw [this]
      exact Nat.mod_lt _ (by norm_num)
    · have := allB_spec h1 j hj
      rw [← hm]
      exact Nat.le_of_ble_eq_true this
  · rcases Nat.lt_or_ge k 6 with hk6 | hk6
    · rw [gen_eq_lv, hr.1 _ (by omega), e1, Nat.ble_eq_true_of_le (by omega : bound i ≤ 2 * k + 2)]
      change evL n (2 * k + 2) = _
      exact evL_digit n (by omega)
    · exact hr.2 k hk6

/-- Let `n ≥ 6` and `m ≤ 6`. If the signed permutation of the outer letters with index `y` agrees
with the product of those with indices `x` and `w` on the first `m` generators, then
`(hp n w)⁻¹ * (hp n x)⁻¹ * hp n y` fixes these generators. -/
theorem hp_fixes {y x w m : ℕ} (hm : m ≤ 6)
    (h : ∀ k < m, HF y (2 * k + 2) = HF x (HF w (2 * k + 2))) :
    Fixes m ((hp n w)⁻¹ * (hp n x)⁻¹ * hp n y) := by
  intro k hk
  have hd : 2 * k + 2 < 16 := by omega
  have hw : HF w (2 * k + 2) < 16 := field4_lt _ _
  have e : hp n y (lv n (2 * k + 2)) = hp n x (hp n w (lv n (2 * k + 2))) := by
    rw [(hp_rep hn y).1.1.1 _ hd, h k hk, (hp_rep hn w).1.1.1 _ hd, evL_digit n hw,
      (hp_rep hn x).1.1.1 _ hw]
  rw [gen_eq_lv]
  change (hp n w)⁻¹ ((hp n x)⁻¹ (hp n y (lv n (2 * k + 2)))) = _
  rw [e]
  exact ((congrArg _ ((hp n x).symm_apply_apply _)).trans ((hp n w).symm_apply_apply _))

end Group

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
