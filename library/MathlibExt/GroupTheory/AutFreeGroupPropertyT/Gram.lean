/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Squares

/-!
# Inner products of the certificate vectors

The inner product of two integer combinations of orbit vectors, taken over the signed permutations
of the outer letters, collapses to a sum over double cosets that the tables name.

## Main results

* `quad_adds`: the computation of a block adds a sum of squared norms to the value of the tree.
* `sq_nonneg`: this sum is non-negative.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration
open scoped InnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : MulAut (FreeGroup (Fin n)) → E}

private theorem IsOrbitMap.absorb (hu : IsOrbitMap u) {m : ℕ} {b q : MulAut (FreeGroup (Fin n))}
    (hb : b ∈ signedPerm (Fin n)) (hf : Fixes m b) (hq : ActsOn m q)
    (g : MulAut (FreeGroup (Fin n))) : u (g * (b * q)) = u (g * q) := by
  rw [show g * (b * q) = g * q * (q⁻¹ * b * q) by group, hu.mul_right _ _ (conj_mem hb hf hq)]

/- Collapse of a double sum of inner products over coset representatives. -/
private theorem IsOrbitMap.inner_collapse (hu : IsOrbitMap u) {I J R : ℕ} {f g : ℕ → ℝ}
    {p q : MulAut (FreeGroup (Fin n))} {M M' : ℕ → MulAut (FreeGroup (Fin n))}
    {m m' : ℕ → ℕ → ℕ} {ρ : ℕ → ℕ} {C : ℕ → ℝ}
    (hm : ∀ x < I, ∀ w < J, m x w < J ∧ m' x w < J ∧ m' x (m x w) = w ∧ m x (m' x w) = w)
    (hM : ∀ x < I, ∀ w < J, u (M' (m x w) * q) = u (M x * (M' w * q)))
    (hρ : ∀ w < J, ρ w < R ∧ kk u (p⁻¹ * M' w * q) = C (ρ w)) :
    ⟪∑ x ∈ Finset.range I, f x • u (M x * p), ∑ y ∈ Finset.range J, g y • u (M' y * q)⟫_ℝ =
      ∑ r ∈ Finset.range R, (∑ w ∈ Finset.range J,
        if ρ w = r then ∑ x ∈ Finset.range I, f x * g (m x w) else 0) * C r := by
  have h1 : ∀ x ∈ Finset.range I, ⟪f x • u (M x * p),
      ∑ y ∈ Finset.range J, g y • u (M' y * q)⟫_ℝ =
        ∑ w ∈ Finset.range J, f x * g (m x w) * C (ρ w) := by
    intro x hx
    have hx := Finset.mem_range.mp hx
    rw [inner_sum]
    symm
    refine Finset.sum_nbij' (m x) (m' x) (fun w hw => Finset.mem_range.mpr
      (hm x hx w (Finset.mem_range.mp hw)).1) (fun w hw => Finset.mem_range.mpr
      (hm x hx w (Finset.mem_range.mp hw)).2.1) (fun w hw => (hm x hx w
      (Finset.mem_range.mp hw)).2.2.1) (fun w hw => (hm x hx w
      (Finset.mem_range.mp hw)).2.2.2) fun w hw => ?_
    have hw := Finset.mem_range.mp hw
    rw [real_inner_smul_left, real_inner_smul_right, hM x hx w hw, hu.inner_mul_left, hu.inner_eq,
      ← mul_assoc p⁻¹, (hρ w hw).2, mul_assoc]
  rw [sum_inner, Finset.sum_congr rfl h1, Finset.sum_comm,
    Finset.sum_congr rfl fun r _ => Finset.sum_mul (Finset.range J) _ (C r),
    Finset.sum_comm (s := Finset.range R)]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (hρ w (Finset.mem_range.mp hw)).1),
    Finset.sum_mul]

/-! ### Vectors of the certificate -/

private theorem kinds_ok : ∀ a < 4, ∀ j < nth 0 numL a, nth 0 offL a + j < 118 ∧
    bound (nth 0 offL a + j) = 2 * nth 0 lettersL a + 2 ∧ nth 0 lettersL a ≤ 6 := by
  decide +kernel

private theorem mids_ok : ∀ c < 6,
    (∀ x < nth 0 cntL (nth 0 fstL c), nth 0 midL (nth 0 fstL c) + x ≤ 55) ∧
    ∀ w < nth 0 cntL (nth 0 sndL c), nth 0 midL (nth 0 sndL c) + w ≤ 55 := by
  decide +kernel

private theorem pairs_ok : ∀ c < 7, nth 0 fstL c < 4 ∧ nth 0 sndL c < 4 := by decide +kernel

private theorem mid_hp {h : ℕ} (hh : h ≤ 55) : mid n h = hp n h := by
  unfold mid
  rw [Nat.ble_eq_true_of_le hh]

private theorem mid_pt {h : ℕ} (hh : 56 ≤ h) : mid n h = pt n (kpt h) := by
  unfold mid
  cases hb : Nat.ble h 55 with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

/-- The combination of the vectors of the point `i` of kind `a`, moved by the middle factors of this
kind, with the outer function `φ` as coefficients. -/
noncomputable def fam (u : MulAut (FreeGroup (Fin n)) → E) (φ a i : ℕ) : E :=
  ∑ x ∈ Finset.range (nth 0 cntL a),
    (outv φ x : ℝ) • u (mid n (nth 0 midL a + x) * pt n (nth 0 offL a + i))

private theorem mult_cast (c φ ψ r : ℕ) : (mult c φ ψ r : ℝ) =
    ∑ w ∈ Finset.range (nth 0 cntL (nth 0 sndL c)), if red c w = r then
      ∑ x ∈ Finset.range (nth 0 cntL (nth 0 fstL c)), (outv φ x : ℝ) * outv ψ (mm c x w)
      else 0 := by
  rw [mult, sumZ_eq, Int.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases hb : Nat.beq (red c w) r with
  | true =>
    rw [ite_eq_left (Nat.eq_of_beq_eq_true hb)]
    change ((sumZ _ _ : ℤ) : ℝ) = _
    rw [sumZ_eq, Int.cast_sum]
    exact Finset.sum_congr rfl fun x _ => Int.cast_mul _ _
  | false =>
    rw [ite_eq_right (Nat.ne_of_beq_eq_false hb)]
    exact Int.cast_zero

private theorem mm_perm {c : ℕ} (hc : c < 7) : ∀ x < nth 0 cntL (nth 0 fstL c),
    ∀ w < nth 0 cntL (nth 0 sndL c), mm c x w < nth 0 cntL (nth 0 sndL c) ∧
      mmInv c x w < nth 0 cntL (nth 0 sndL c) ∧ mmInv c x (mm c x w) = w ∧
        mm c x (mmInv c x w) = w := by
  intro x hx w hw
  obtain ⟨h1, h2⟩ := of_both (allB_spec (allB_spec (allB_spec chkPerm_ok c hc) x hx) w hw)
  obtain ⟨h1, h3⟩ := of_both h1
  obtain ⟨h2, h4⟩ := of_both h2
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h3, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h4⟩

section

variable (hn : 6 ≤ n) (hu : IsOrbitMap u)
include hn hu

private theorem mid_mul {c : ℕ} (hc : c < 7) {x w j : ℕ} (hx : x < nth 0 cntL (nth 0 fstL c))
    (hw : w < nth 0 cntL (nth 0 sndL c)) (hj : j < nth 0 numL (nth 0 sndL c)) :
    u (mid n (nth 0 midL (nth 0 sndL c) + mm c x w) * pt n (nth 0 offL (nth 0 sndL c) + j)) =
      u (mid n (nth 0 midL (nth 0 fstL c) + x) *
        (mid n (nth 0 midL (nth 0 sndL c) + w) * pt n (nth 0 offL (nth 0 sndL c) + j))) := by
  obtain ⟨hj1, hj2, hj3⟩ := kinds_ok _ (pairs_ok c hc).2 j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
  · have hs := mids_ok c hc'
    rw [mid_hp (hs.2 _ (mm_perm hc x hx w hw).1), mid_hp (hs.1 x hx), mid_hp (hs.2 w hw)]
    have h := allB_spec (allB_spec (allB_spec chkMul_ok c hc') x hx) w hw
    have hf := hp_fixes hn hj3 fun k hk => Nat.eq_of_beq_eq_true (allB_spec h k hk)
    have hb : ∀ y x w, (hp n w)⁻¹ * (hp n x)⁻¹ * hp n y ∈ signedPerm (Fin n) := fun y x w =>
      mul_mem (mul_mem (inv_mem (hp_rep hn w).2) (inv_mem (hp_rep hn x).2)) (hp_rep hn y).2
    have := hu.absorb (hb _ _ _) hf (pt_actsOn hn hj1 hj2 hj3)
      (hp n (nth 0 midL (nth 0 fstL c) + x) * hp n (nth 0 midL (nth 0 sndL c) + w))
    rw [← mul_assoc (hp n (nth 0 midL (nth 0 fstL c) + x)), ← this]
    congr 1
    change _ = _ * _ * (_ * _ * hp n (nth 0 midL (nth 0 sndL c) + mm c x w) * _)
    simp only [Nat.add_eq]
    group
  · have h := chain_mem hn (.cons (pt_rep hn _).1 (.cons (pt_rep hn _).1 (.cons (pt_rep hn _).2
      (.cons (pt_rep hn _).2 (.cons (pt_rep hn _).2 .nil)))))
      (allB_spec (allB_spec (allB_spec chkKlein_ok x hx) w hw) j hj)
    change u (mid n (56 + Nat.xor x w) * pt n (79 + j)) =
      u (mid n (56 + x) * (mid n (56 + w) * pt n (79 + j)))
    rw [mid_pt (by omega), mid_pt (by omega), mid_pt (by omega),
      ← hu.mul_right (pt n (kpt (56 + x)) * (pt n (kpt (56 + w)) * pt n (79 + j))) _ h]
    congr 1
    simp only [compL, Nat.add_eq]
    group

private theorem kk_red {c : ℕ} (hc : c < 7) {w i j : ℕ} (hw : w < nth 0 cntL (nth 0 sndL c))
    (hi : i < nth 0 numL (nth 0 fstL c)) (hj : j < nth 0 numL (nth 0 sndL c)) :
    red c w < nth 0 nclL c ∧
      kk u ((pt n (nth 0 offL (nth 0 fstL c) + i))⁻¹ * mid n (nth 0 midL (nth 0 sndL c) + w) *
        pt n (nth 0 offL (nth 0 sndL c) + j)) =
      kk u ((pt n (nth 0 offL (nth 0 fstL c) + i))⁻¹ *
        mid n (nth 0 midL (nth 0 sndL c) + red c w) * pt n (nth 0 offL (nth 0 sndL c) + j)) := by
  obtain ⟨hi1, hi2, hi3⟩ := kinds_ok _ (pairs_ok c hc).1 i hi
  obtain ⟨hj1, hj2, hj3⟩ := kinds_ok _ (pairs_ok c hc).2 j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
  · obtain ⟨h1, h2⟩ := of_both (allB_spec (allB_spec chkRed_ok c hc') w hw)
    obtain ⟨h2, h3⟩ := of_both h2
    have h1 : red c w < nth 0 nclL c := Nat.le_of_ble_eq_true h1
    refine ⟨h1, ?_⟩
    have hs := mids_ok c hc'
    have hncl : ∀ c < 6, nth 0 nclL c ≤ nth 0 cntL (nth 0 sndL c) := by decide +kernel
    rw [mid_hp (hs.2 w hw), mid_hp (hs.2 _ (h1.trans_le (hncl c hc')))]
    set β := hp n (shift c w)
    set p := pt n (nth 0 offL (nth 0 fstL c) + i)
    set q := pt n (nth 0 offL (nth 0 sndL c) + j)
    set M := hp n (nth 0 midL (nth 0 sndL c) + w)
    set N := hp n (nth 0 midL (nth 0 sndL c) + red c w)
    have hf : Fixes _ (N⁻¹ * β⁻¹ * M) :=
      hp_fixes hn hj3 fun k hk => Nat.eq_of_beq_eq_true (allB_spec h2 k hk)
    have hβ : Fixes (nth 0 lettersL (nth 0 fstL c)) β := by
      intro k hk
      have hd : 2 * k + 2 < 16 := by omega
      have e : HF (shift c w) (2 * k + 2) = 2 * k + 2 :=
        Nat.eq_of_beq_eq_true (allB_spec h3 k hk)
      rw [gen_eq_lv, (hp_rep hn _).1.1.1 _ hd, e, evL_digit n hd]
    have hβm : β ∈ signedPerm (Fin n) := (hp_rep hn _).2
    have hb : N⁻¹ * β⁻¹ * M ∈ signedPerm (Fin n) :=
      mul_mem (mul_mem (inv_mem (hp_rep hn _).2) (inv_mem hβm)) (hp_rep hn _).2
    have hq : ActsOn _ q := pt_actsOn hn hj1 hj2 hj3
    have e1 : u (M * q) = u (β * (N * q)) := by
      rw [← mul_assoc β, ← hu.absorb hb hf hq (β * N)]
      congr 1; group
    have e2 : u (β⁻¹ * p) = u p := by
      simpa using hu.absorb (inv_mem hβm) hβ.inv (pt_actsOn hn hi1 hi2 hi3) 1
    rw [mul_assoc, ← hu.inner_eq, e1, ← mul_inv_cancel_left β p, hu.inner_mul_left, e2,
      mul_inv_cancel_left, hu.inner_eq, mul_assoc]
  · exact ⟨hw, rfl⟩

private theorem kk_table {c : ℕ} (hc : c < 7) {i j r : ℕ} (hr : r < nth 0 nclL c)
    (hi : i < nth 0 numL (nth 0 fstL c)) (hj : j < nth 0 numL (nth 0 sndL c))
    (hij : nth 0 rowL c = 0 → i ≤ j) :
    kk u ((pt n (nth 0 offL (nth 0 fstL c) + i))⁻¹ * mid n (nth 0 midL (nth 0 sndL c) + r) *
      pt n (nth 0 offL (nth 0 sndL c) + j)) = kk u (cg n (entryT c i j r % 256)) := by
  have hT : chkTable c = true := by
    rcases Nat.lt_or_ge c 3 with h | h
    · exact allB_spec chkTable_ok₀ c h
    · interval_cases c
      exacts [chkTable_ok₃, chkTable_ok₄, chkTable_ok₅, chkTable_ok₆]
  have h := allB_spec hT j hj
  refine kk_of_ent hu hn (allB_spec (allB_spec h i ?_) r hr)
  cases hb : Nat.beq (nth 0 rowL c) 0 with
  | true => exact Nat.lt_succ_of_le (hij (Nat.eq_of_beq_eq_true hb))
  | false => exact hi

/- **The inner product of two certificate vectors.** -/
private theorem inner_fam {c φ ψ i j : ℕ} (hc : c < 7) (hi : i < nth 0 numL (nth 0 fstL c))
    (hj : j < nth 0 numL (nth 0 sndL c)) (hij : nth 0 rowL c = 0 → i ≤ j) :
    ⟪fam u φ (nth 0 fstL c) i, fam u ψ (nth 0 sndL c) j⟫_ℝ =
      ∑ r ∈ Finset.range (nth 0 nclL c),
        (mult c φ ψ r : ℝ) * kk u (cg n (entryT c i j r % 256)) := by
  simp_rw [mult_cast]
  exact hu.inner_collapse (mm_perm hc) (fun x hx w hw => mid_mul hn hu hc hx hw hj) fun w hw => by
    obtain ⟨h1, h2⟩ := kk_red hn hu hc hw hi hj
    exact ⟨h1, h2.trans (kk_table hn hu hc h1 hi hj hij)⟩

end

/-! ### Blocks -/

/-- The vector of a point of a block: the combination `fam` for its outer function and its point
index, in the kind of this function. -/
noncomputable def vec (u : MulAut (FreeGroup (Fin n)) → E) (p : Pnt) : E :=
  fam u p.1 (nth 0 kindL p.1) p.2.1

private theorem nth_lt {b d : ℕ} (hd : d < b) (l : List ℕ) (h : ∀ a ∈ l, a < b) (i : ℕ) :
    nth d l i < b := by
  induction l generalizing i with
  | nil => exact hd
  | cons a l ih =>
    cases i with
    | zero => exact h a (by simp)
    | succ i => exact ih (fun x hx => h x (by simp [hx])) i

private theorem ptype_spec : ∀ a < 4, ∀ b < 4, nth 7 pairL (Nat.add (Nat.mul 4 a) b) < 7 →
    nth 0 fstL (nth 7 pairL (Nat.add (Nat.mul 4 a) b)) = a ∧
      nth 0 sndL (nth 7 pairL (Nat.add (Nat.mul 4 a) b)) = b := by
  decide +kernel

/-- The value of the class `q` for the map `u`: the matrix coefficient at the representative of the
class. -/
noncomputable def cls (u : MulAut (FreeGroup (Fin n)) → E) (q : ℕ) : ℝ := kk u (cg n q)

section

variable (hn : 6 ≤ n) (hu : IsOrbitMap u)
include hn hu

private theorem addP_adds (p q : Pnt) (x : ℤ) :
    Adds (cls u) (addP p q x) (x * ⟪vec u p, vec u q⟫_ℝ) := by
  intro T f hT h
  cases hv : valid p q with
  | false =>
    unfold addP at h
    rw [hv] at h
    exact absurd h (by simp)
  | true =>
    unfold addP at h
    rw [hv] at h
    replace h : force (ptype p q) (fun c => force p.1 fun φ => force q.1 fun ψ =>
      force p.2.1 fun i => force q.2.1 fun j => forceZ x fun x =>
        addG c φ ψ i j x (nth 0 nclL c) T f) = true := h
    rw [force_eq, force_eq, force_eq, force_eq, force_eq, forceZ_eq] at h
    obtain ⟨T', h1, h2, h3⟩ := addG_adds (cls u) _ _ _ _ _ _ _ T f hT h
    refine ⟨T', h1, h2, ?_⟩
    have hv' : (Nat.blt (ptype p q) 7 && Nat.blt p.2.1 (nth 0 numL (nth 0 fstL (ptype p q))) &&
      Nat.blt q.2.1 (nth 0 numL (nth 0 sndL (ptype p q))) &&
      Bool.rec true (Nat.ble p.2.1 q.2.1) (Nat.beq (nth 0 rowL (ptype p q)) 0)) = true := hv
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hv'
    obtain ⟨⟨⟨v1, v2⟩, v3⟩, v4⟩ := hv'
    have v1 : ptype p q < 7 := Nat.le_of_ble_eq_true v1
    have v4 : nth 0 rowL (ptype p q) = 0 → p.2.1 ≤ q.2.1 := by
      intro h0
      rw [h0] at v4
      exact Nat.le_of_ble_eq_true v4
    have hk : ∀ φ, nth 0 kindL φ < 4 := nth_lt (by norm_num) _ (by decide)
    obtain ⟨k1, k2⟩ := ptype_spec _ (hk p.1) _ (hk q.1) v1
    have k1 : nth 0 fstL (ptype p q) = nth 0 kindL p.1 := k1
    have k2 : nth 0 sndL (ptype p q) = nth 0 kindL q.1 := k2
    have hg := inner_fam hn hu (φ := p.1) (ψ := q.1) v1 (Nat.le_of_ble_eq_true v2)
      (Nat.le_of_ble_eq_true v3) v4
    rw [k1, k2] at hg
    rw [h3, vec, vec, hg]
    rfl

/-- The sum of squares of a block, expanded: the sum over its points `p` of the inner product of the
vector of `p` with itself times `dot p.2.2 p.2.2`, and over the later points `q` of the inner
products of the vectors of `p` and `q` times `2 * dot p.2.2 q.2.2`. -/
noncomputable def sq (u : MulAut (FreeGroup (Fin n)) → E) : List Pnt → ℝ
  | [] => 0
  | p :: P => (dot p.2.2 p.2.2 : ℝ) * ⟪vec u p, vec u p⟫_ℝ +
      ((P.map fun q => ((2 * dot p.2.2 q.2.2 : ℤ) : ℝ) * ⟪vec u p, vec u q⟫_ℝ).sum + sq u P)

private theorem cross_adds (p : Pnt) (P : List Pnt) : Adds (cls u) (cross p P)
    (P.map fun q => ((2 * dot p.2.2 q.2.2 : ℤ) : ℝ) * ⟪vec u p, vec u q⟫_ℝ).sum := by
  induction P with
  | nil => exact adds_id _
  | cons q P ih =>
    rw [List.map_cons, List.sum_cons]
    exact (addP_adds hn hu p q _).comp ih

/-- For `n ≥ 6` and an orbit map `u`, the computation `quad P` of a block adds the sum of squares
`sq u P` of the block to the value of the tree, when the class `q` has the value `cls u q`. -/
theorem quad_adds (P : List Pnt) : Adds (cls u) (quad P) (sq u P) := by
  induction P with
  | nil => exact adds_id _
  | cons p P ih =>
    exact (addP_adds hn hu p p _).comp ((cross_adds hn hu p P).comp ih)

end

/-! ### Positivity -/

/- The entry `i` of a row. -/
private def rowv (a i : ℕ) : ℤ := dec (field 32 a i)

private theorem rowv_eq_zero {a i : ℕ} (h : Nat.succ (Nat.div (Nat.log2 a) 32) ≤ i) :
    rowv a i = 0 := by
  have h' : a.log2 / 32 + 1 ≤ i := h
  have : field 32 a i = 0 := by
    change (a >>> (32 * i)) % 2 ^ 32 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt, Nat.zero_mod]
    refine Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    omega
  rw [rowv, this]; rfl

private theorem dot_eq {a b N : ℕ} (h : Nat.succ (Nat.div (Nat.log2 a) 32) ≤ N) :
    (dot a b : ℝ) = ∑ i ∈ Finset.range N, (rowv a i : ℝ) * rowv b i := by
  rw [dot, sumZ_eq, Int.cast_sum]
  rw [← Finset.sum_subset (Finset.range_mono h) fun i _ hi => by
    rw [rowv_eq_zero (by simpa using hi), Int.cast_zero, zero_mul]]
  exact Finset.sum_congr rfl fun i _ => Int.cast_mul _ _

/- The coordinate `i` of a block: the combination of its vectors with the entries `i` of the
rows. -/
private noncomputable def coord (u : MulAut (FreeGroup (Fin n)) → E) (P : List Pnt) (i : ℕ) : E :=
  (P.map fun p => (rowv p.2.2 i : ℝ) • vec u p).sum

private theorem sq_eq (P : List Pnt) {N : ℕ}
    (hN : ∀ p ∈ P, Nat.succ (Nat.div (Nat.log2 p.2.2) 32) ≤ N) :
    sq u P = ∑ i ∈ Finset.range N, ‖coord u P i‖ ^ 2 := by
  induction P with
  | nil => simp [sq, coord]
  | cons p P ih =>
    have hp := hN p (by simp)
    have key : (P.map fun q => ((2 * dot p.2.2 q.2.2 : ℤ) : ℝ) * ⟪vec u p, vec u q⟫_ℝ).sum =
        ∑ i ∈ Finset.range N, 2 * ⟪(rowv p.2.2 i : ℝ) • vec u p, coord u P i⟫_ℝ := by
      clear ih hN
      induction P with
      | nil => simp [coord]
      | cons q P ih =>
        rw [List.map_cons, List.sum_cons, ih, Int.cast_mul, dot_eq hp, Finset.mul_sum,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [coord, List.map_cons, List.sum_cons, inner_add_right, real_inner_smul_right,
          real_inner_smul_left]
        push_cast
        ring
    rw [sq, key, ih fun q hq => hN q (by simp [hq]), dot_eq hp, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : coord u (p :: P) i = (rowv p.2.2 i : ℝ) • vec u p + coord u P i := by
      rw [coord, List.map_cons, List.sum_cons]; rfl
    rw [e, norm_add_sq_real, norm_smul, mul_pow, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      sq_abs]
    ring

/-- The sum of squares of a block is non-negative, for every map `u`. -/
theorem sq_nonneg (P : List Pnt) : 0 ≤ sq u P := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ P, Nat.succ (Nat.div (Nat.log2 p.2.2) 32) ≤ N := by
    induction P with
    | nil => exact ⟨0, by simp⟩
    | cons p P ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨max (Nat.succ (Nat.div (Nat.log2 p.2.2) 32)) N, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_max_left _ _
      · exact (hN q hq).trans (le_max_right _ _)
  rw [sq_eq P hN]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) 2

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
