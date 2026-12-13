/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib

/-! # Fixed determinants at a prescribed entry content -/

namespace MetaMathlibExt

open Finset Matrix

private abbrev R (p m : ℕ) :=
  ZMod (p ^ m)

private def D (p m k : ℕ) : Ideal (R p m) :=
  Ideal.span {((p : R p m) ^ k)}

private abbrev V (p m : ℕ) :=
  R p m × R p m

private def pool (p m k : ℕ) : Set (V p m) :=
  (D p m k : Set _) ×ˢ (D p m k : Set _)

private def shell (p m k : ℕ) :=
  pool p m k \ pool p m (k + 1)

private def detV {p m : ℕ} (x y : V p m) :=
  x.1 * y.2 - x.2 * y.1

private theorem dmem {p m k : ℕ} {x : R p m} : x ∈ D p m k ↔ (p : R p m) ^ k ∣ x :=
  Ideal.mem_span_singleton

private theorem decD (p m : ℕ) {i j : ℕ} (h : i ≤ j) : D p m j ≤ D p m i :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)

private theorem decPool (p m : ℕ) {i j : ℕ} (h : i ≤ j) : pool p m j ⊆ pool p m i :=
  Set.prod_mono (decD p m h) (decD p m h)

private theorem sizeD (p m k : ℕ) [Fact p.Prime] (h : k ≤ m) :
    Nat.card (D p m k) = p ^ (m - k) := by
  have hp := Fact.out (p := p.Prime)
  let x := (p : R p m) ^ k
  have e : (D p m k).toAddSubgroup = AddSubgroup.zmultiples x := by
    ext a
    change a ∈ D p m k ↔ _
    rw [dmem, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨u, rfl⟩; refine ⟨(u.val : ℤ), ?_⟩; simp [x, zsmul_eq_mul, mul_comm]
    · rintro ⟨u, rfl⟩; exact ⟨u, by simp [x, zsmul_eq_mul, mul_comm]⟩
  change Nat.card (D p m k).toAddSubgroup = _
  rw [e, Nat.card_zmultiples]; change addOrderOf ((p : R p m) ^ k) = _
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ hp.ne_zero),
    Nat.gcd_eq_right (Nat.pow_dvd_pow p h), Nat.pow_div h hp.pos]

private theorem sizePool (p m k : ℕ) [Fact p.Prime] (h : k ≤ m) :
    (pool p m k).ncard = p ^ (2 * (m - k)) := by
  rw [pool, Set.ncard_prod]; change Nat.card (D p m k) * Nat.card (D p m k) = _
  rw [sizeD _ _ _ h, mul_comm 2, pow_mul, pow_two]

private theorem sizeShell (p m r : ℕ) [Fact p.Prime] (h : r < m) :
    (shell p m r).ncard = p ^ (2 * (m - r)) - p ^ (2 * (m - (r + 1))) := by
  rw [shell, Set.ncard_sdiff (decPool p m (Nat.le_succ r)), sizePool _ _ _ h.le,
    sizePool _ _ _ h]

private theorem unit_factor {p m r : ℕ} [Fact p.Prime] (x : R p m) (hx : x ∈ D p m r)
    (hn : x ∉ D p m (r + 1)) : ∃ u : (R p m)ˣ, x = (p : R p m) ^ r * u := by
  obtain ⟨v, hv⟩ := dmem.mp hx
  have nd : ¬p ∣ v.val := by
    rintro ⟨n, e⟩; apply hn; apply dmem.mpr
    use (n : R p m); rw [hv, ← ZMod.natCast_zmod_val v, e, Nat.cast_mul, pow_succ, mul_assoc]
  have hu : IsUnit v := by
    rw [← ZMod.natCast_zmod_val v, ZMod.isUnit_iff_coprime]
    exact ((Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr nd).symm.pow_right _
  exact ⟨hu.unit, by simpa using hv⟩

private def form {p m : ℕ} (x : V p m) (t : ℕ) : D p m t × D p m t →+ R p m
    where
  toFun y := detV x (y.1, y.2)
  map_zero' := by simp [detV]
  map_add' y z := by simp [detV, mul_add]; ring

private theorem image_form {p m r : ℕ} [Fact p.Prime] (t : ℕ) (x : V p m)
    (hx : x ∈ shell p m r) : (form x t).range = (D p m (r + t)).toAddSubgroup := by
  ext d
  change (∃ y, form x t y = d) ↔ d ∈ D p m (r + t)
  have A := hx.1.1; have B := hx.1.2
  constructor
  · rintro ⟨⟨y, z⟩, rfl⟩; apply dmem.mpr; rw [pow_add]
    exact
      dvd_sub (mul_dvd_mul (dmem.mp A) (dmem.mp z.prop))
        (mul_dvd_mul (dmem.mp B) (dmem.mp y.prop))
  · intro hd; obtain ⟨w, hw⟩ := dmem.mp hd
    by_cases e : x.1 ∈ D p m (r + 1)
    · have ne : x.2 ∉ D p m (r + 1) := fun h ↦ hx.2 ⟨e, h⟩
      obtain ⟨u, hu⟩ := unit_factor _ B ne
      refine
        ⟨(⟨(p : R p m) ^ t * (-((u⁻¹ : (R p m)ˣ) : R p m) * w), dmem.mpr ⟨_, rfl⟩⟩, 0), ?_⟩
      change x.1 * 0 - x.2 * ((p : R p m) ^ t * _) = _
      rw [hw, hu, pow_add]; simp; ring_nf; simp [mul_comm, mul_left_comm]
    · obtain ⟨u, hu⟩ := unit_factor _ A e
      refine
        ⟨(0, ⟨(p : R p m) ^ t * (((u⁻¹ : (R p m)ˣ) : R p m) * w), dmem.mpr ⟨_, rfl⟩⟩), ?_⟩
      change x.1 * ((p : R p m) ^ t * _) - x.2 * 0 = _
      rw [hw, hu, pow_add]; simp; ring_nf; simp [mul_comm, mul_left_comm]

open Classical in
private theorem column_fiber {p m r : ℕ} [Fact p.Prime] (t : ℕ) (ht : t ≤ m) (hrt : r + t ≤ m)
    (x : V p m) (hx : x ∈ shell p m r) (d : R p m) :
    Nat.card { y : D p m t × D p m t // form x t y = d } =
      if d ∈ D p m (r + t) then p ^ (m + r - t) else 0 := by
  classical
  let f := form x t
  have E := image_form t x hx
  have C : Nat.card f.range = p ^ (m - (r + t)) := by
    change Nat.card (form x t).range = _;
    rw [E]; exact sizeD p m _ hrt
  have K := AddSubgroup.card_ker_mul_card_range f
  rw [C, Nat.card_prod, sizeD p m t ht] at K
  have N : Nat.card f.ker = p ^ (m + r - t) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out (p := p.Prime)).pos (m - (r + t)))
    rw [K, ← pow_add, ← pow_add]; congr 1; omega
  split_ifs with hd
  · obtain ⟨y, hy⟩ : d ∈ f.range := by change d ∈ (form x t).range; rw [E]; exact hd
    subst d; exact (Nat.card_congr (f.fiberEquivKer y)).trans N
  · apply Nat.card_eq_zero.mpr; left
    refine ⟨fun y ↦ hd ?_⟩
    change d ∈ (D p m (r + t)).toAddSubgroup; rw [← E]; exact ⟨y.val, y.prop⟩

private def half (p m r t : ℕ) (d : R p m) : Set (V p m × V p m) :=
  {z | z.1 ∈ shell p m r ∧ z.2 ∈ pool p m t ∧ detV z.1 z.2 = d}

private def both (p m r : ℕ) (d : R p m) : Set (V p m × V p m) :=
  {z |
    z ∈ ((pool p m r ×ˢ pool p m r) \ (pool p m (r + 1) ×ˢ pool p m (r + 1))) ∧
      detV z.1 z.2 = d}

open Classical in
private theorem half_count (p m r t : ℕ) [Fact p.Prime] (_hr : r < m) (hrt : r + t ≤ m)
    (d : R p m) :
    (half p m r t d).ncard =
      (shell p m r).ncard * (if (p : R p m) ^ (r + t) ∣ d then p ^ (m + r - t) else 0) := by
  classical
  let fs : Fintype (shell p m r) := Fintype.ofFinite _
  let e :
    half p m r t d ≃ (Σ x : shell p m r, { y : D p m t × D p m t // form x.val t y = d }) :=
    { toFun := fun ⟨⟨x, y⟩, hx, hy, hd⟩ ↦ ⟨⟨x, hx⟩, ⟨(⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩), hd⟩⟩
      invFun := fun ⟨x, y⟩ ↦
        ⟨(x.val, (y.val.1, y.val.2)), x.prop, ⟨y.val.1.prop, y.val.2.prop⟩, y.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change Nat.card _ = _
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [column_fiber t (by omega) hrt _ (Subtype.prop _), dmem, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]; rfl

private theorem partition (p m r : ℕ) [Fact p.Prime] (d : R p m) :
    (both p m r d).ncard = (half p m r r d).ncard + (half p m r (r + 1) (-d)).ncard := by
  classical
  have mono := decPool p m (Nat.le_succ r)
  have eq (x y : V p m) : detV y x = -detV x y := by unfold detV; ring
  let e : both p m r d ≃ half p m r r d ⊕ half p m r (r + 1) (-d) :=
    { toFun := fun ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hn⟩, hd⟩ ↦
        if h : x ∈ pool p m (r + 1) then
          .inr ⟨(y, x), ⟨hy, fun w ↦ hn ⟨h, w⟩⟩, h, (eq x y).trans (congrArg Neg.neg hd)⟩
        else .inl ⟨(x, y), ⟨hx, h⟩, hy, hd⟩
      invFun := fun i ↦
        match i with
        | .inl ⟨⟨x, y⟩, hs, hy, hd⟩ => ⟨(x, y), ⟨⟨hs.1, hy⟩, fun h ↦ hs.2 h.1⟩, hd⟩
        | .inr ⟨⟨y, x⟩, hs, hx, hd⟩ =>
          ⟨(x, y), ⟨⟨mono hx, hs.1⟩, fun h ↦ hs.2 h.2⟩, by rw [eq y x, hd, neg_neg]⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hn⟩, hd⟩;
        by_cases h : x ∈ pool p m (r + 1) <;> simp [h]
      right_inv := by
        rintro (⟨⟨x, y⟩, hs, hy, hd⟩ | ⟨⟨y, x⟩, hs, hx, hd⟩)
        · simp [hs.2]
        · simp [hx] }
  exact (Nat.card_congr e).trans Nat.card_sum

private theorem scaled_zero (p m : ℕ) (x : R p m) {k : ℕ} (h : m ≤ k) :
    (p : R p m) ^ k ∣ x ↔ x = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  have z : (p : R p m) ^ m = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [pow_add, z, zero_mul, zero_dvd_iff]

private theorem big_count (p m r : ℕ) [Fact p.Prime] (hr : r < m) (hi : m ≤ r + r)
    (d : R p m) :
    (both p m r d).ncard = if d = 0 then p ^ (4 * (m - r)) - p ^ (4 * (m - (r + 1))) else 0 := by
  classical
  let all (k : ℕ) := pool p m k ×ˢ pool p m k
  have zero (z : V p m × V p m) (hz : z ∈ all r) : detV z.1 z.2 = 0 := by
    apply (scaled_zero p m _ hi).mp; rw [pow_add]; apply dvd_sub
    · exact mul_dvd_mul (dmem.mp hz.1.1) (dmem.mp hz.2.2)
    · exact mul_dvd_mul (dmem.mp hz.1.2) (dmem.mp hz.2.1)
  have size (k : ℕ) (hk : k ≤ m) : (all k).ncard = p ^ (4 * (m - k)) := by
    dsimp [all];
    rw [Set.ncard_prod, sizePool _ _ _ hk, ← pow_add]; congr 1; omega
  by_cases h : d = 0
  · subst d; rw [ite_eq_left rfl]
    have eq : both p m r 0 = all r \ all (r + 1) := by
      ext z;
      exact ⟨And.left, fun h ↦ ⟨h, zero z h.1⟩⟩
    rw [eq,
      Set.ncard_sdiff
        (Set.prod_mono (decPool _ _ (Nat.le_succ _)) (decPool _ _ (Nat.le_succ _))),
      size _ hr.le, size _ hr]
  · rw [ite_eq_right h];
    have e : both p m r d = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro z hz;
      exact h (hz.2.symm.trans (zero z hz.1.1))
    rw [e, Set.ncard_empty]

open Classical in
/-- **Determinant fibers by entry content at prime powers**

For matrices of size two modulo a positive power of a prime, prescribe the determinant and the
largest common power of the prime dividing all four entries, capped at the modulus exponent.
At the cap only the zero matrix occurs. If twice the content exponent reaches the modulus
exponent, every determinant is zero. Write $p^m$ for the modulus and $p^r$ for the content, and let
$\mathbf 1$ be the indicator function. If $2r\ge m$ and $r<m$, the count at determinant zero is
$p^{4(m-r)}-p^{4(m-r-1)}$. If $2r<m$, the count at determinant $d$ is
$\bigl(p^{2(m-r)}-p^{2(m-r-1)}\bigr)
\bigl(p^m\,\mathbf 1[p^{2r}\mid d]+p^{m-1}\,\mathbf 1[p^{2r+1}\mid d]\bigr)$.

Source: Paul Garrett, [Distribution of determinant powers on p-adic matrices](https://www-users.cse.umn.edu/~garrett/m/v/det_power_distn.pdf#page=1),
§0.1, p. 1, and §0.6, pp. 3–5, for determinant shells and integral matrices. The counts at
finite level separated by entry content are derived here. -/
public theorem determinant_fibers_by_entry_content_at_prime_powers (p m r : ℕ) [Fact p.Prime]
    (_hm : 0 < m) (hr : r ≤ m) (d : ZMod (p ^ m)) :
    let R := ZMod (p ^ m)
    let divs (k : ℕ) (M : Matrix (Fin 2) (Fin 2) R) := ∀ i j, (p : R) ^ k ∣ M i j
    Nat.card
        { M : Matrix (Fin 2) (Fin 2) R // M.det = d ∧ divs r M ∧ (r = m ∨ ¬divs (r + 1) M) } =
      if r = m then (if d = 0 then 1 else 0)
      else
        if m ≤ 2 * r then (if d = 0 then p ^ (4 * (m - r)) - p ^ (4 * (m - (r + 1))) else 0)
        else
          (p ^ (2 * (m - r)) - p ^ (2 * (m - (r + 1)))) *
            ((if (p : R) ^ (2 * r) ∣ d then p ^ m else 0) +
              (if (p : R) ^ (2 * r + 1) ∣ d then p ^ (m - 1) else 0)) := by
  intro R' divs
  classical
  by_cases h : r = m
  · subst r; rw [ite_eq_left rfl]
    have only (M : Matrix (Fin 2) (Fin 2) R') : divs m M ↔ M = 0 := by
      constructor
      · intro w; ext i j; exact (scaled_zero p m _ le_rfl).mp (w i j)
      · rintro rfl i j; exact dvd_zero _
    by_cases hd : d = 0
    · subst d; simp only [only, true_or, and_true, ite_true]
      let e : { M : Matrix (Fin 2) (Fin 2) R' // M.det = 0 ∧ M = 0 } ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨0, by simp, rfl⟩
          left_inv := fun M ↦ Subtype.ext M.prop.2.symm
          right_inv := fun _ ↦ rfl }
      exact (Nat.card_congr e).trans (by simp)
    · rw [ite_eq_right hd]; apply Nat.card_eq_zero.mpr; left; refine ⟨fun M ↦ hd ?_⟩
      have eq := (only M.val).mp M.prop.2.1
      rw [← M.prop.1, eq, Matrix.det_zero]
  · have lt := lt_of_le_of_ne hr h
    rw [ite_eq_right h];
    let e : Matrix (Fin 2) (Fin 2) R' ≃ V p m × V p m :=
      { toFun := fun M ↦ ((M 0 0, M 1 0), (M 0 1, M 1 1))
        invFun := fun ⟨⟨a, c⟩, b, d⟩ ↦ !![a, b; c, d]
        left_inv := by intro M; ext i j; fin_cases i <;> fin_cases j <;> rfl
        right_inv := fun _ ↦ rfl }
    have pool_mem (k : ℕ) (M : Matrix (Fin 2) (Fin 2) R') :
      e M ∈ pool p m k ×ˢ pool p m k ↔ divs k M := by
      change ((_ ∈ D p m k ∧ _ ∈ D p m k) ∧ _ ∈ D p m k ∧ _ ∈ D p m k) ↔ ∀ i j, _
      simp only [dmem]
      change
        (((p : R') ^ k ∣ M 0 0 ∧ (p : R') ^ k ∣ M 1 0) ∧
            (p : R') ^ k ∣ M 0 1 ∧ (p : R') ^ k ∣ M 1 1) ↔
          _
      constructor
      · rintro ⟨⟨a, c⟩, b, d⟩ i j; fin_cases i <;> fin_cases j <;> assumption
      · exact fun h ↦ ⟨⟨h 0 0, h 1 0⟩, h 0 1, h 1 1⟩
    let E :=
      e.subtypeEquiv (p := fun M ↦ M.det = d ∧ divs r M ∧ (r = m ∨ ¬divs (r + 1) M)) (q :=
        fun z ↦ z ∈ both p m r d)
        (fun M ↦ by
          change _ ↔ (_ ∧ ¬_) ∧ detV (e M).1 (e M).2 = d
          rw [pool_mem, pool_mem]; simp only [h, false_or];
          have ed : detV (e M).1 (e M).2 = M.det := by
            rw [Matrix.det_fin_two];
            change M 0 0 * M 1 1 - M 1 0 * M 0 1 = _; ring
          rw [ed]; tauto)
    rw [Nat.card_congr E]; change (both p m r d).ncard = _
    by_cases hi : m ≤ 2 * r
    · rw [ite_eq_left hi]; exact big_count p m r lt (by omega) d
    · rw [ite_eq_right hi, partition, half_count _ _ _ _ lt (by omega),
        half_count _ _ _ _ lt (by omega), sizeShell _ _ _ lt, mul_add]
      have A : r + r = 2 * r := by omega
      have B : r + (r + 1) = 2 * r + 1 := by omega
      have C : m + r - (r + 1) = m - 1 := by omega
      simp only [A, B, C, Nat.add_sub_cancel, dvd_neg]
      split_ifs <;> rfl

end MetaMathlibExt
