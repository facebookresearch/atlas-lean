/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Deletion

/-!
# Braids that preserve a system of blocks

For a partition of all strands into nonempty consecutive blocks, a braid mapping the subgroup of
block products into itself has a unique outer braid acting on the blocks and a row braid for each
block. These determine the braid, and every size-preserving outer braid and choice of rows can be
realised (`exists_out`, `exists_row`, `eq_of_rows`, `exists_lift`).
-/

public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n m : ℕ} {s : ℕ → ℕ}

/-- The index map adding the starting offset of block `i`. -/
private def bi (s : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun t => off s i + t

private theorem lab_block (hs : off s m = n) {i : ℕ} (hi : i < m) {r : ℕ} (hr : r ≤ s i) :
    Lab n r (bi s i) := by
  have := off_lt s hi
  exact ⟨fun t ht => by unfold bi; omega, fun t t' h _ => by unfold bi; omega⟩

private theorem lab_first (hs : off s m = n) (h1 : ∀ i < m, 1 ≤ s i) : Lab n m (off s) := by
  refine ⟨fun i hi => ?_, fun i i' h h' => ?_⟩
  · have := off_lt s hi; have := h1 i hi; omega
  · have := off_lt s h; have := h1 i (by omega); omega

private theorem kil_blk_one {r : ℕ} {j : ℕ → ℕ} {l p : ℕ}
    (h : ∀ t, l ≤ t → t < l + p → ∀ i < r, j i ≠ t) : kil n r j (blk n l p) = 1 := by
  induction p with
  | zero => rw [blk_zero, map_one]
  | succ p ih =>
    rw [blk_succ, map_mul, ih fun t h₁ h₂ => h t h₁ (by omega),
      kil_gx_one (h _ (by omega) (by omega)),
      mul_one]

/-- Keeping one strand of each block undoes the insertion of the blocks. -/
private theorem kil_cab_of {j : ℕ → ℕ} (hj : Lab n m j)
    (h : ∀ i < m, off s i ≤ j i ∧ j i < off s i + s i)
    (x : Fr m) : kil n m j (cab n m s x) = x := by
  have hc : ∀ l ≤ m, cnt m j (off s l) = l := by
    intro l hl
    apply cnt_eq hl
    intro i hi
    obtain ⟨h₁, h₂⟩ := h i hi
    constructor
    · intro h₃
      by_contra h₄
      have := off_mono s (show l ≤ i by omega)
      omega
    · intro h₃
      have := off_lt s h₃
      omega
  have : (kil n m j).comp (cab n m s) = MonoidHom.id _ := by
    apply hom_ext_gx
    intro i hi
    rw [MonoidHom.comp_apply, cab_gx hi]
    have h₁ := kil_blk hj (off s i) (s i)
    have h₂ : cnt m j (off s i + s i) = i + 1 := by rw [← off_succ]; exact hc (i + 1) hi
    rw [hc i hi.le, h₂, pp] at h₁
    exact mul_left_cancel h₁
  exact DFunLike.congr_fun this x

private theorem kil_first (hs : off s m = n) (h1 : ∀ i < m, 1 ≤ s i) (x : Fr m) :
    kil n m (off s) (cab n m s x) = x :=
  kil_cab_of (lab_first hs h1) (fun i hi => ⟨le_rfl, by have := h1 i hi; omega⟩) x

private theorem cab_injective (hs : off s m = n) (h1 : ∀ i < m, 1 ≤ s i) :
    Function.Injective (cab n m s) :=
  Function.LeftInverse.injective (kil_first hs h1)

private theorem kil_block_emb (hs : off s m = n) {i : ℕ} (hi : i < m) (x : Fr (s i)) :
    kil n (s i) (bi s i) (emb n (off s i) (s i) x) = x := by
  have : (kil n (s i) (bi s i)).comp (emb n (off s i) (s i)) = MonoidHom.id _ := by
    apply hom_ext_gx
    intro t ht
    rw [MonoidHom.comp_apply, emb_gx ht]
    exact kil_gx (lab_block hs hi le_rfl) ht
  exact DFunLike.congr_fun this x

private theorem block_disjoint {i i' : ℕ} (h : i ≠ i') {t t' : ℕ} (ht : t < s i) (ht' : t' < s i') :
    off s i + t ≠ off s i' + t' := by
  rcases Nat.lt_or_ge i i' with h' | h'
  · have := off_lt s h'; omega
  · have := off_lt s (show i' < i by omega); omega

private theorem kil_block_emb_ne {i i' : ℕ} (h : i ≠ i') (x : Fr (s i')) :
    kil n (s i) (bi s i) (emb n (off s i') (s i') x) = 1 := by
  have : (kil n (s i) (bi s i)).comp (emb n (off s i') (s i')) = 1 := by
    apply hom_ext_gx
    intro t ht
    rw [MonoidHom.comp_apply, emb_gx ht, kil_gx_one]
    · rfl
    · intro t' ht'; exact block_disjoint h ht' ht
  exact DFunLike.congr_fun this x

private theorem emb_bd (l p : ℕ) : emb n l p (bd p) = blk n l p := emb_pp le_rfl

/-- When the blocks cover all strands, every free generator comes from one of them. -/
private theorem gx_block (hs : off s m = n) {t : ℕ} (ht : t < n) :
    ∃ i < m, ∃ t' < s i, gx n t = emb n (off s i) (s i) (gx (s i) t') := by
  obtain ⟨i, hi, h₁, h₂⟩ := exists_block s (hs.symm ▸ ht)
  refine ⟨i, hi, t - off s i, by omega, ?_⟩
  rw [emb_gx (by omega), show off s i + (t - off s i) = t by omega]

/-! ### The outer braid -/

/-- The braid `h` acts on the products over the blocks as the braid `u`. -/
@[expose] def Out (n m : ℕ) (s : ℕ → ℕ) (h : BraidGroup n) (u : BraidGroup m) : Prop :=
  ∀ x, act n h (cab n m s x) = cab n m s (act m u x)

/-- Outer braids multiply. -/
theorem Out.mul {h h' : BraidGroup n} {u u' : BraidGroup m} (H : Out n m s h u)
    (H' : Out n m s h' u') :
    Out n m s (h * h') (u * u') := fun x => by rw [act_mul, act_mul, H', H]

/-- The trivial braid has a trivial outer braid. -/
private theorem Out.one : Out n m s 1 1 := fun x => by rw [act_one, act_one]

/-- The outer braid of an inverse. -/
theorem Out.inv {h : BraidGroup n} {u : BraidGroup m} (H : Out n m s h u) : Out n m s h⁻¹ u⁻¹ := by
  intro x
  have := H (act m u⁻¹ x)
  rw [act_act_inv] at this
  rw [← this, act_inv_act]

/-- The outer braid of a power. -/
theorem Out.pow {h : BraidGroup n} {u : BraidGroup m} (H : Out n m s h u) (k : ℕ) :
    Out n m s (h ^ k) (u ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact Out.one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul H

/-- The outer braid of an integer power. -/
theorem Out.zpow {h : BraidGroup n} {u : BraidGroup m} (H : Out n m s h u) (k : ℤ) :
    Out n m s (h ^ k) (u ^ k) := by
  cases k with
  | ofNat k => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact H.pow k
  | negSucc k => rw [zpow_negSucc, zpow_negSucc]; exact (H.pow _).inv

/-- For nonempty blocks of total size `n`, the outer braid is unique. -/
theorem Out.unique (hs : off s m = n) (h1 : ∀ i < m, 1 ≤ s i) {h : BraidGroup n}
    {u u' : BraidGroup m}
    (H : Out n m s h u) (H' : Out n m s h u') : u = u' := by
  apply act_injective m
  ext x : 1
  exact cab_injective hs h1 ((H x).symm.trans (H' x))

/-- For nonempty blocks of total size `n`, a braid mapping the subgroup of block products into
itself acts on it as an outer braid. -/
theorem exists_out (hs : off s m = n) (h1 : ∀ i < m, 1 ≤ s i) {h : BraidGroup n}
    (H : ∀ x, act n h (cab n m s x) ∈ (cab n m s).range) : ∃ u, Out n m s h u := by
  obtain ⟨j', b', hj', hb⟩ := del h (off s) (lab_first hs h1)
  have hne : ∀ l < m, ∃ t < m, off s l ≤ j' t ∧ j' t < off s l + s l := by
    intro l hl
    by_contra hn
    push Not at hn
    have h₁ : kil n m j' (blk n (off s l) (s l)) = 1 := by
      apply kil_blk_one
      intro t h₁ h₂ i hi e
      have := hn i hi (by omega)
      omega
    obtain ⟨y, hy⟩ := H (gx m l)
    have h₂ := hb (cab n m s (gx m l))
    rw [cab_gx hl, h₁, map_one, ← cab_gx hl, ← hy, kil_first hs h1] at h₂
    rw [h₂, map_one] at hy
    have h₃ : cab n m s (gx m l) = cab n m s 1 := by
      rw [map_one, ← act_inv_act h (cab n m s (gx m l)), ← hy, map_one]
    have h₄ := cab_injective hs h1 h₃
    rw [gx_of hl] at h₄
    exact FreeGroup.of_ne_one _ h₄
  choose! t ht₁ ht₂ using hne
  have hm : ∀ l l', l < l' → l' < m → t l < t l' := by
    intro l l' h₁ h₂
    by_contra h₃
    have a₁ := ht₂ l (by omega)
    have a₂ := ht₂ l' h₂
    have a₃ := off_lt s h₁
    have a₄ : j' (t l') ≤ j' (t l) := by
      rcases Nat.lt_or_ge (t l') (t l) with h₄ | h₄
      · exact (hj'.mono _ _ h₄ (ht₁ l (by omega))).le
      · rw [show t l' = t l by omega]
    omega
  have hid := smono_eq (r := m) (a := 0) hm (fun i hi => ⟨Nat.zero_le _, by
    have := ht₁ i hi; omega⟩)
  have hk : ∀ x, kil n m j' (cab n m s x) = x := by
    apply kil_cab_of hj'
    intro i hi
    have := ht₂ i hi
    rwa [hid i hi, Nat.zero_add] at this
  refine ⟨b', fun x => ?_⟩
  obtain ⟨y, hy⟩ := H x
  have h₂ := hb (cab n m s x)
  rw [hk, ← hy, kil_first hs h1] at h₂
  rw [← hy, h₂]

/-! ### The braids inside the blocks -/

/-- Deleting to `r` positions from the start of block `i` after `h` agrees with deleting from the
start of block `l` before acting by `b`. -/
def RowRel (n : ℕ) (s : ℕ → ℕ) (h : BraidGroup n) (r i l : ℕ) (b : BraidGroup r) : Prop :=
  ∀ x, kil n r (bi s i) (act n h x) = act r b (kil n r (bi s l) x)

/-- Rows multiply along the motion of the blocks. -/
theorem RowRel.mul {h h' : BraidGroup n} {r i l l' : ℕ} {b b' : BraidGroup r}
    (H : RowRel n s h r i l b) (H' : RowRel n s h' r l l' b') :
    RowRel n s (h * h') r i l' (b * b') :=
  fun x => by rw [act_mul, act_mul, H, H']

/-- For blocks of total size `n` and `l < m`, the row from `l` to `i` of length `r ≤ s l` is
unique. -/
theorem RowRel.unique (hs : off s m = n) {h : BraidGroup n} {r i l : ℕ} {b b' : BraidGroup r}
    (hl : l < m) (hr : r ≤ s l) (H : RowRel n s h r i l b) (H' : RowRel n s h r i l b') :
    b = b' := by
  apply act_injective r
  ext y : 1
  obtain ⟨x, rfl⟩ := kil_surjective (lab_block hs hl hr) y
  exact (H x).symm.trans (H' x)

/-- The trivial braid admits the trivial row from any block to itself. -/
theorem RowRel.one {r i : ℕ} : RowRel n s 1 r i i 1 := fun x => by rw [act_one, act_one]

/-- For blocks of total size `n`, the product of block braids admits each factor as its row on the
corresponding block. -/
theorem rowRel_prodb (hs : off s m = n) (v : ∀ i, BraidGroup (s i)) {i : ℕ} (hi : i < m) :
    RowRel n s (prodb n s v m) (s i) i i (v i) := by
  have : (kil n (s i) (bi s i)).comp (act n (prodb n s v m)).toMonoidHom =
      (act (s i) (v i)).toMonoidHom.comp (kil n (s i) (bi s i)) := by
    apply hom_ext_gx
    intro t ht
    obtain ⟨i', hi', t', ht', e⟩ := gx_block hs ht
    change kil n (s i) (bi s i) (act n (prodb n s v m) (gx n t)) =
      act (s i) (v i) (kil n (s i) (bi s i) (gx n t))
    rw [e, act_prodb v hs.le hi']
    by_cases h : i = i'
    · subst h
      rw [kil_block_emb hs hi, kil_block_emb hs hi]
    · rw [kil_block_emb_ne h, kil_block_emb_ne h, map_one]
  exact fun x => DFunLike.congr_fun this x

/-- For blocks of total size `n`, a product of block braids admits a trivial outer braid. -/
theorem out_prodb (hs : off s m = n) (v : ∀ i, BraidGroup (s i)) : Out n m s (prodb n s v m) 1 := by
  have : (act n (prodb n s v m)).toMonoidHom.comp (cab n m s) = cab n m s := by
    apply hom_ext_gx
    intro i hi
    change act n (prodb n s v m) (cab n m s (gx m i)) = cab n m s (gx m i)
    rw [cab_gx hi, ← emb_bd, act_prodb v hs.le hi, act_bd]
  intro x
  rw [act_one]
  exact DFunLike.congr_fun this x

/-- For blocks of total size `n`, an outer braid preserves block sizes, and the original braid has
a row for each block from its preimage under the outer permutation. -/
theorem exists_row (hs : off s m = n) {h : BraidGroup n} {u : BraidGroup m} (H : Out n m s h u)
    {i : ℕ}
    (hi : i < m) : s ((pmn m u)⁻¹ i) = s i ∧
      ∃ b : BraidGroup (s i), RowRel n s h (s i) i ((pmn m u)⁻¹ i) b := by
  have key : ∀ i < m, ∃ (j' : ℕ → ℕ) (b' : BraidGroup (s i)), Lab n (s i) j' ∧
      (∀ x, kil n (s i) (bi s i) (act n h x) = act (s i) b' (kil n (s i) j' x)) ∧
      ∀ t < s i, off s ((pmn m u)⁻¹ i) ≤ j' t ∧
        j' t < off s ((pmn m u)⁻¹ i) + s ((pmn m u)⁻¹ i) := by
    intro i hi
    obtain ⟨j', b', hj', hb⟩ := del h (bi s i) (lab_block hs hi le_rfl)
    refine ⟨j', b', hj', hb, fun t ht => ?_⟩
    obtain ⟨l, hl, h₁, h₂⟩ := exists_block s (m := m) (hs.symm ▸ hj'.lt t ht)
    have hli : pmn m u l = i := by
      by_contra hne
      have h₃ : kil n (s i) j' (blk n (off s l) (s l)) = 1 := by
        have h₄ := hb (cab n m s (gx m l))
        obtain ⟨hlt, w, hw⟩ := act_gx_perm u hl
        rw [H, hw, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, cab_gx hlt, cab_gx hl,
          ← emb_bd, kil_block_emb_ne (Ne.symm hne), mul_one, mul_inv_cancel] at h₄
        have h₅ := congrArg (act (s i) b'⁻¹) h₄
        rw [act_inv_act, map_one] at h₅
        exact h₅.symm
      exact no_kept hj' h₃ ht ⟨h₁, h₂⟩
    have : (pmn m u)⁻¹ i = l := by rw [← hli, perm_inv_self]
    rw [this]; exact ⟨h₁, h₂⟩
  have hle : ∀ i < m, s i ≤ s ((pmn m u)⁻¹ i) := by
    intro i hi
    obtain ⟨j', b', hj', _, h₃⟩ := key i hi
    by_contra h₄
    push Not at h₄
    -- the kept strands are too many for the block
    set l := (pmn m u)⁻¹ i
    have h₅ : (Finset.range (s i)).card ≤ (Finset.Ico (off s l) (off s l + s l)).card := by
      apply Finset.card_le_card_of_injOn j'
      · intro t ht
        have := h₃ t (Finset.mem_range.mp ht)
        simp only [Finset.coe_Ico, Set.mem_Ico]; exact this
      · intro t ht t' ht' e
        exact hj'.inj (Finset.mem_range.mp ht) (Finset.mem_range.mp ht') e
    rw [Finset.card_range, Nat.card_Ico] at h₅
    omega
  have hsum : ∑ i ∈ Finset.range m, s i = ∑ i ∈ Finset.range m, s ((pmn m u)⁻¹ i) := by
    symm
    apply Finset.sum_nbij' (fun i => (pmn m u)⁻¹ i) (fun i => pmn m u i)
    · intro i hi; exact Finset.mem_range.mpr (pmn_inv_lt u (Finset.mem_range.mp hi))
    · intro i hi; exact Finset.mem_range.mpr (act_gx_perm u (Finset.mem_range.mp hi)).1
    · intro i _; exact perm_self_inv _ _
    · intro i _; exact perm_inv_self _ _
    · intro i _; rfl
  have heq := (Finset.sum_eq_sum_iff_of_le (fun i hi => hle i (Finset.mem_range.mp hi))).mp hsum
  have hsi := (heq i (Finset.mem_range.mpr hi)).symm
  refine ⟨hsi, ?_⟩
  obtain ⟨j', b', hj', hb, h₃⟩ := key i hi
  refine ⟨b', fun x => ?_⟩
  rw [hb, kil_congr hj' (smono_eq hj'.mono fun t ht => by
    have := h₃ t ht; rw [hsi] at this; exact this)]
  rfl

/-- For blocks of total size `n`, two braids with a common outer braid and matching rows on all
blocks are equal. -/
theorem eq_of_rows (hs : off s m = n) {a b : BraidGroup n} {u : BraidGroup m} (ha : Out n m s a u)
    (hb : Out n m s b u)
    (h : ∀ i < m, ∃ v : BraidGroup (s i), RowRel n s a (s i) i ((pmn m u)⁻¹ i) v ∧
      RowRel n s b (s i) i ((pmn m u)⁻¹ i) v) : a = b := by
  have H : Out n m s (b⁻¹ * a) 1 := by
    have := hb.inv.mul ha
    rwa [inv_mul_cancel] at this
  have hrow : ∀ l < m, RowRel n s (b⁻¹ * a) (s l) l l 1 := by
    intro l hl
    have hi := (act_gx_perm u hl).1
    set i := pmn m u l with hidef
    have e : (pmn m u)⁻¹ i = l := by rw [hidef, perm_inv_self]
    obtain ⟨v, h₁, h₂⟩ := h i hi
    have h₃ := (exists_row hs ha hi).1
    rw [e] at h₁ h₂ h₃
    intro x
    rw [h₃, act_one]
    have h₄ := h₂ (act n (b⁻¹ * a) x)
    rw [act_mul, act_act_inv, h₁] at h₄
    have h₅ := congrArg (act (s i) v⁻¹) h₄
    rw [act_inv_act, act_inv_act] at h₅
    rw [act_mul]; exact h₅.symm
  obtain ⟨v, hv⟩ := eq_prodb hs (b⁻¹ * a) (fun i hi => by
    have := H (gx m i)
    rwa [act_one, cab_gx hi] at this)
  have h₁ : ∀ i < m, v i = 1 := by
    intro i hi
    have := rowRel_prodb hs v hi
    rw [← hv] at this
    exact this.unique hs hi le_rfl (hrow i hi)
  have h₂ : prodb n s v m = 1 := by
    have : ∀ k ≤ m, prodb n s v k = 1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [prodb, ih (by omega), h₁ k (by omega), map_one, one_mul]
    exact this m le_rfl
  rw [h₂, inv_mul_eq_one] at hv
  exact hv.symm

/-- For blocks of total size `n`, any size-preserving outer braid is realised with any rows. -/
theorem exists_lift (hs : off s m = n) (u : BraidGroup m)
    (hu : ∀ i < m, s (pmn m u i) = s i) (v : ∀ i, BraidGroup (s i)) :
    ∃ a : BraidGroup n, Out n m s a u ∧ ∀ i < m, RowRel n s a (s i) i ((pmn m u)⁻¹ i) (v i) := by
  obtain ⟨g, hg⟩ := exists_cable u s hs
  have e : cab n m (fun l => s (pmn m u l)) = cab n m s := by
    apply hom_ext_gx
    intro i hi
    rw [cab_gx hi, cab_gx hi, hu i hi]
    congr 1
    exact off_congr fun l hl => hu l (by omega)
  rw [e] at hg
  have hg' : Out n m s g u := hg
  have hrow : ∀ i, ∃ w : BraidGroup (s i), i < m → RowRel n s g (s i) i ((pmn m u)⁻¹ i) w := by
    intro i
    by_cases hi : i < m
    · obtain ⟨w, hw⟩ := (exists_row hs hg' hi).2
      exact ⟨w, fun _ => hw⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose w hw using hrow
  refine ⟨prodb n s (fun i => v i * (w i)⁻¹) m * g, ?_, fun i hi => ?_⟩
  · have := (out_prodb hs (fun i => v i * (w i)⁻¹)).mul hg'
    rwa [one_mul] at this
  · have := (rowRel_prodb hs (fun i => v i * (w i)⁻¹) hi).mul (hw i hi)
    rwa [inv_mul_cancel_right] at this

end MathlibExt.GroupTheory.BraidRoots.Internal
