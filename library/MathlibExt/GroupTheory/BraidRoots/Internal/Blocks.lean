/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Artin
public import MathlibExt.GroupTheory.BraidRoots.Internal.Faithful
public import MathlibExt.GroupTheory.BraidRoots.Internal.StepOne
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Braids on blocks of consecutive strands

Braids on one block of consecutive strands, products of such braids (`eq_prodb`), and braids that
move whole blocks (`exists_cable`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n : ℕ}

/-- Two homomorphisms from a free group agree if they agree on the generators. -/
theorem hom_ext_gx {p : ℕ} {M : Type*} [Monoid M] {f g : Fr p →* M}
    (h : ∀ k < p, f (gx p k) = g (gx p k)) : f = g := by
  apply FreeGroup.ext_hom
  intro k
  rw [of_eq_gx]
  exact h _ k.isLt

/-- Equivariance of a homomorphism of free groups can be checked on generators. -/
private theorem equiv_of_gen {p : ℕ} (Φ : BraidGroup p →* BraidGroup n) (f : Fr p →* Fr n)
    (gen : ∀ k, k < p - 1 → ∀ j, j < p →
      act n (Φ (sg p k)) (f (gx p j)) = f (act p (sg p k) (gx p j)))
    (b : BraidGroup p) (x : Fr p) : act n (Φ b) (f x) = f (act p b x) := by
  have gen' : ∀ k, k < p - 1 → ∀ x, act n (Φ (sg p k)) (f x) = f (act p (sg p k) x) := by
    intro k hk x
    have : (act n (Φ (sg p k))).toMonoidHom.comp f = f.comp (act p (sg p k)).toMonoidHom :=
      hom_ext_gx (gen k hk)
    exact DFunLike.congr_fun this x
  induction b using braid_induction generalizing x with
  | h1 => rw [map_one, act_one, act_one]
  | hg k hk b ih => rw [map_mul, act_mul, act_mul, ih, gen' k hk]
  | hi k hk b ih =>
    rw [map_mul, act_mul, act_mul, ih, map_inv]
    have h := gen' k hk (act p (sg p k)⁻¹ (act p b x))
    rw [act_act_inv] at h
    rw [← h, act_inv_act]

/-! ### Shifted braids -/

/-- Braids on `p` strands as braids on the strands `l, …, l + p - 1`; trivial if `n < l + p`. -/
def shl (n l p : ℕ) : BraidGroup p →* BraidGroup n :=
  if h : l + p ≤ n then
    braidLift (fun i => sg n (l + i.val))
      (by
        intro i j hij
        have hj := j.isLt
        rw [show l + j.val = l + i.val + 1 by omega]
        exact sg_braid n (l + i.val) (by omega))
      (by intro i j hij; exact sg_far n (l + i.val) (l + j.val) (by omega))
  else 1

private theorem shl_sg {l p k : ℕ} (h : l + p ≤ n) (hk : k < p - 1) :
    shl n l p (sg p k) = sg n (l + k) := by
  rw [shl, dite_eq_left h]
  exact braidLift_sg _ _ _ hk

/-- The homomorphism shifting indices by `l`, sending out-of-range generators to `1`. -/
def emb (n l p : ℕ) : Fr p →* Fr n := FreeGroup.lift fun k => gx n (l + k.val)

/-- For `k < p`, shifting sends generator `k` to `gx n (l + k)`. -/
theorem emb_gx {l p k : ℕ} (hk : k < p) : emb n l p (gx p k) = gx n (l + k) := by
  rw [gx_of hk]; simp [emb]

/-- For `l + p ≤ n`, a shifted braid acts on its own block like the original braid. -/
theorem act_shl {l p : ℕ} (h : l + p ≤ n) (b : BraidGroup p) (x : Fr p) :
    act n (shl n l p b) (emb n l p x) = emb n l p (act p b x) := by
  apply equiv_of_gen
  intro k hk j hj
  rw [shl_sg h hk, emb_gx hj, act_sg_gx (by omega), act_sg_gx hk]
  by_cases h₁ : j = k
  · rw [ite_eq_left (by omega), ite_eq_left h₁, map_mul, map_mul, map_inv, emb_gx (by omega),
      emb_gx (by omega), Nat.add_assoc]
  · by_cases h₂ : j = k + 1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h₁, ite_eq_left h₂,
        emb_gx (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h₁, ite_eq_right h₂,
        emb_gx hj]

/-- For `l + p ≤ n`, a shifted braid fixes the generators outside its block. -/
theorem act_shl_far {l p : ℕ} (h : l + p ≤ n) (b : BraidGroup p) {j : ℕ} (hj : j < l ∨ l + p ≤ j) :
    act n (shl n l p b) (gx n j) = gx n j := by
  induction b using braid_induction with
  | h1 => rw [map_one, act_one]
  | hg k hk b ih =>
    rw [map_mul, act_mul, ih, shl_sg h hk, act_sg_gx (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  | hi k hk b ih =>
    rw [map_mul, act_mul, ih, map_inv, shl_sg h hk, act_sg_inv_gx (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega)]

private theorem closure_le_shl {l p : ℕ} (h : l + p ≤ n) :
    Subgroup.closure {s | ∃ k, l ≤ k ∧ k + 1 < l + p ∧ s = sg n k} ≤ (shl n l p).range := by
  rw [Subgroup.closure_le]
  rintro _ ⟨k, h₁, h₂, rfl⟩
  exact ⟨sg p (k - l), by rw [shl_sg h (by omega), show l + (k - l) = k by omega]⟩

/-! ### Products over blocks -/

private theorem blk_succ' (l p : ℕ) : blk n l (p + 1) = gx n l * blk n (l + 1) p := by
  induction p with
  | zero => rw [blk_succ, blk_zero, blk_zero, one_mul, mul_one, Nat.add_zero]
  | succ p ih =>
    rw [blk_succ, ih, blk_succ, mul_assoc, show l + (p + 1) = l + 1 + p by omega]

private theorem blk_fix {b : BraidGroup n} {l p : ℕ}
    (h : ∀ j, l ≤ j → j < l + p → act n b (gx n j) = gx n j) :
    act n b (blk n l p) = blk n l p := by
  induction p with
  | zero => rw [blk_zero, map_one]
  | succ p ih =>
    rw [blk_succ, map_mul, ih fun j h₁ h₂ => h j h₁ (by omega), h _ (by omega) (by omega)]

/-- For `k ≤ p`, shifting sends the partial product of length `k` to the block product of length
`k` starting at `l`. -/
theorem emb_pp {l p : ℕ} {k : ℕ} (hk : k ≤ p) : emb n l p (pp p k) = blk n l k := by
  induction k with
  | zero => rw [pp, map_one, blk_zero]
  | succ k ih => rw [pp, map_mul, ih (by omega), emb_gx (by omega), blk_succ]

/-- The starting offset of block `i` is the sum of the sizes of all earlier blocks. -/
def off (s : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, s j

/-- The first block starts at zero. -/
theorem off_zero (s : ℕ → ℕ) : off s 0 = 0 := by simp [off]

/-- The next offset is the current offset plus the current block size. -/
theorem off_succ (s : ℕ → ℕ) (i : ℕ) : off s (i + 1) = off s i + s i :=
  Finset.sum_range_succ s i

/-- Block offsets are nondecreasing. -/
theorem off_mono (s : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : off s i ≤ off s j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => Nat.zero_le _)

/-- A block ends before any later block begins. -/
theorem off_lt (s : ℕ → ℕ) {i j : ℕ} (h : i < j) : off s i + s i ≤ off s j := by
  rw [← off_succ]; exact off_mono s h

/-- Every strand before `off s m` lies in one of the first `m` blocks. -/
theorem exists_block (s : ℕ → ℕ) {m t : ℕ} (h : t < off s m) :
    ∃ i < m, off s i ≤ t ∧ t < off s i + s i := by
  induction m with
  | zero => rw [off_zero] at h; omega
  | succ m ih =>
    rw [off_succ] at h
    by_cases h' : t < off s m
    · obtain ⟨i, h₁, h₂⟩ := ih h'
      exact ⟨i, by omega, h₂⟩
    · exact ⟨m, by omega, by omega, h⟩

/-- The start of a block depends only on the sizes of the blocks before it. -/
theorem off_congr {s s' : ℕ → ℕ} {m : ℕ} (h : ∀ i < m, s i = s' i) : off s m = off s' m := by
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

/-- The homomorphism that sends each generator to the product over the corresponding block. -/
def cab (n m : ℕ) (s : ℕ → ℕ) : Fr m →* Fr n :=
    FreeGroup.lift fun i => blk n (off s i.val) (s i.val)

/-- The cabling homomorphism on a generator. -/
theorem cab_gx {m : ℕ} {s : ℕ → ℕ} {i : ℕ} (hi : i < m) :
    cab n m s (gx m i) = blk n (off s i) (s i) := by
  rw [gx_of hi]; simp [cab]

private theorem cab_pp {m : ℕ} {s : ℕ → ℕ} {i : ℕ} (hi : i ≤ m) :
    cab n m s (pp m i) = pp n (off s i) := by
  induction i with
  | zero => rw [pp, map_one, off_zero, pp]
  | succ i ih => rw [pp, map_mul, ih (by omega), cab_gx (by omega), pp_blk, off_succ]

/-- When the first `m` blocks have total size `n`, cabling preserves the boundary product. -/
theorem cab_bd {m : ℕ} {s : ℕ → ℕ} (h : off s m = n) : cab n m s (bd m) = bd n := by
  have := cab_pp (n := n) (s := s) (le_refl m)
  rw [this, h]

/-- The product of braids on the blocks. -/
def prodb (n : ℕ) (s : ℕ → ℕ) (u : ∀ i, BraidGroup (s i)) : ℕ → BraidGroup n
  | 0 => 1
  | i + 1 => prodb n s u i * shl n (off s i) (s i) (u i)

private theorem prodb_congr {s : ℕ → ℕ} {u v : ∀ i, BraidGroup (s i)} {m : ℕ}
    (h : ∀ i < m, u i = v i) :
    prodb n s u m = prodb n s v m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [prodb, prodb, ih fun i hi => h i (by omega), h m (by omega)]

private theorem act_prodb_far {s : ℕ → ℕ} (u : ∀ i, BraidGroup (s i)) {m : ℕ} (hm : off s m ≤ n)
    {t : ℕ}
    (ht : off s m ≤ t) : act n (prodb n s u m) (gx n t) = gx n t := by
  induction m with
  | zero => rw [prodb, act_one]
  | succ m ih =>
    rw [off_succ] at hm ht
    rw [prodb, act_mul, act_shl_far hm _ (Or.inr ht), ih (by omega) (by omega)]

/-- A braid that fixes the generators of a block fixes everything in the block. -/
theorem act_emb_fix {b : BraidGroup n} {l p : ℕ}
    (h : ∀ k < p, act n b (gx n (l + k)) = gx n (l + k))
    (x : Fr p) : act n b (emb n l p x) = emb n l p x := by
  have : (act n b).toMonoidHom.comp (emb n l p) = emb n l p := by
    apply hom_ext_gx
    intro k hk
    rw [MonoidHom.comp_apply, emb_gx hk]
    exact h k hk
  exact DFunLike.congr_fun this x

/-- If `off s m ≤ n`, the product of the first `m` block braids acts blockwise on those blocks. -/
theorem act_prodb {s : ℕ → ℕ} (u : ∀ i, BraidGroup (s i)) {m : ℕ} (hm : off s m ≤ n) {i : ℕ}
    (hi : i < m) (x : Fr (s i)) : act n (prodb n s u m) (emb n (off s i) (s i) x) =
      emb n (off s i) (s i) (act (s i) (u i) x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [off_succ] at hm
    rw [prodb, act_mul]
    by_cases h : i = m
    · subst h
      rw [act_shl hm, act_emb_fix]
      intro k _
      exact act_prodb_far u (by omega) (by omega)
    · have h' := off_lt s (show i < m by omega)
      rw [act_emb_fix (b := shl n (off s m) (s m) (u m)), ih (by omega) (by omega)]
      intro k hk
      exact act_shl_far hm _ (Or.inl (by omega))

/-- If `off s m ≤ n` and `b` fixes the first `m` block products, right multiplication by a product
of braids on these blocks makes it fix every generator in them. -/
private theorem block_decomp {s : ℕ → ℕ} {m : ℕ} (hm : off s m ≤ n) (b : BraidGroup n)
    (hb : ∀ i < m, act n b (blk n (off s i) (s i)) = blk n (off s i) (s i)) :
    ∃ u : ∀ i, BraidGroup (s i), ∀ t < off s m, act n (b * prodb n s u m) (gx n t) = gx n t := by
  induction m with
  | zero => exact ⟨fun _ => 1, fun t ht => by rw [off_zero] at ht; omega⟩
  | succ m ih =>
    have hm' : off s m + s m ≤ n := by rwa [← off_succ]
    obtain ⟨u, hu⟩ := ih (by omega) fun i hi => hb i (by omega)
    have h₁ : act n (b * prodb n s u m) (blk n (off s m) (s m)) = blk n (off s m) (s m) := by
      rw [act_mul, blk_fix, hb m (by omega)]
      intro j h₁ _
      exact act_prodb_far u (by omega) h₁
    obtain ⟨g, hg, hg'⟩ := artin_block hm' _ h₁
    obtain ⟨v, rfl⟩ := closure_le_shl hm' hg
    let u' : ∀ i, BraidGroup (s i) := Function.update u m v
    have e₁ : prodb n s u' m = prodb n s u m := prodb_congr fun i hi => by
      simp only [u']; rw [Function.update_of_ne (by omega)]
    have e₂ : u' m = v := Function.update_self _ _ _
    refine ⟨u', fun t ht => ?_⟩
    rw [prodb, e₁, e₂, ← mul_assoc]
    by_cases h : t < off s m
    · rw [act_mul, act_shl_far hm' _ (Or.inl h), hu t h]
    · have := hg' (t - off s m) (by rw [off_succ] at ht; omega)
      rwa [show off s m + (t - off s m) = t by omega] at this

/-- If `m` blocks cover the `n` strands, a braid fixing each block product is a product of braids
on the blocks. -/
theorem eq_prodb {s : ℕ → ℕ} {m : ℕ} (hm : off s m = n) (b : BraidGroup n)
    (hb : ∀ i < m, act n b (blk n (off s i) (s i)) = blk n (off s i) (s i)) :
    ∃ u : ∀ i, BraidGroup (s i), b = prodb n s u m := by
  obtain ⟨u, hu⟩ := block_decomp hm.le b⁻¹ (fun i hi => by
    conv_lhs => rw [← hb i hi]
    exact act_inv_act _ _)
  refine ⟨u, ?_⟩
  have : b⁻¹ * prodb n s u m = 1 := by
    apply act_injective n
    rw [map_one]
    apply aut_ext_gx
    intro k hk
    exact hu k (by omega)
  exact (inv_mul_eq_one.mp this)

/-! ### Crossing two blocks -/

/-- For `l + 1 + q ≤ n`, some braid sends `x_{l+q}` to `x_l` and the length-`q` block product at `l`
to the one at `l + 1` conjugated by `x_l`. It fixes all generators outside `[l, l + 1 + q)`. -/
private theorem cross_one (l q : ℕ) (h : l + 1 + q ≤ n) : ∃ a : BraidGroup n,
    act n a (blk n l q) = gx n l * blk n (l + 1) q * (gx n l)⁻¹ ∧
    act n a (gx n (l + q)) = gx n l ∧
    ∀ t, t < l ∨ l + 1 + q ≤ t → act n a (gx n t) = gx n t := by
  induction q with
  | zero => exact ⟨1, by rw [blk_zero, blk_zero, act_one]; group, by rw [act_one, Nat.add_zero],
      fun t _ => act_one _⟩
  | succ q ih =>
    obtain ⟨a, h₁, h₂, h₃⟩ := ih (by omega)
    have hk : l + q < n - 1 := by omega
    refine ⟨a * sg n (l + q), ?_, ?_, ?_⟩
    · have e : act n (sg n (l + q)) (blk n l q) = blk n l q := blk_fix fun j h₄ h₅ => by
        rw [act_sg_gx hk, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [act_mul, blk_succ, map_mul, e, act_sg_gx hk, ite_eq_left rfl]
      simp only [map_mul, map_inv]
      rw [h₁, h₂, h₃ (l + q + 1) (Or.inr (by omega)), blk_succ, show l + 1 + q = l + q + 1 by omega]
      group
    · rw [act_mul, act_sg_gx hk, ite_eq_right (by omega), ite_eq_left (by omega), h₂]
    · intro t ht
      rw [act_mul, act_sg_gx hk, ite_eq_right (by omega), ite_eq_right (by omega), h₃ t (by omega)]

/-- For `l + p + q ≤ n`, some braid takes the length-`p` block product at `l + q` to the one at `l`,
and the length-`q` product at `l` to the one at `l + p` conjugated by the length-`p` product at `l`.
It fixes all generators outside `[l, l + p + q)`. -/
private theorem cross_blocks (l p q : ℕ) (h : l + p + q ≤ n) : ∃ a : BraidGroup n,
    act n a (blk n l q) = blk n l p * blk n (l + p) q * (blk n l p)⁻¹ ∧
    act n a (blk n (l + q) p) = blk n l p ∧
    ∀ t, t < l ∨ l + p + q ≤ t → act n a (gx n t) = gx n t := by
  induction p with
  | zero => exact ⟨1, by rw [blk_zero, act_one, Nat.add_zero]; group,
      by rw [act_one, blk_zero, blk_zero], fun t _ => act_one _⟩
  | succ p ih =>
    obtain ⟨a, h₁, h₂, h₃⟩ := ih (by omega)
    obtain ⟨r, h₄, h₅, h₆⟩ := cross_one (n := n) (l + p) q (by omega)
    have e : act n r (blk n l p) = blk n l p := blk_fix fun j _ _ => h₆ j (Or.inl (by omega))
    refine ⟨r * a, ?_, ?_, ?_⟩
    · rw [act_mul, h₁, map_mul, map_mul, map_inv, e, h₄, blk_succ,
        show l + (p + 1) = l + p + 1 by omega]
      group
    · rw [act_mul, blk_succ, map_mul, h₂, h₃ _ (Or.inr (by omega)), map_mul, e,
        show l + q + p = l + p + q by omega, h₅, blk_succ]
    · intro t ht
      rw [act_mul, h₃ t (by omega), h₆ t (by omega)]

/-! ### Permutations of the strands -/

/-- The inverse of a permutation undoes it on the left. -/
theorem perm_inv_self {ι : Type*} (σ : Equiv.Perm ι) (x : ι) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

/-- The inverse of a permutation undoes it on the right. -/
theorem perm_self_inv {ι : Type*} (σ : Equiv.Perm ι) (x : ι) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

/-- The permutation of the strands, acting on all natural numbers. -/
def pmn (m : ℕ) : BraidGroup m →* Equiv.Perm ℕ :=
  braidLift (fun i => Equiv.swap i.val (i.val + 1))
    (by
      intro i j h
      rw [← h]
      have h₁ : (i.val : ℕ) ≠ i.val + 1 := by omega
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> omega)
    (by
      intro i j h
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> omega)

/-- For `k < m - 1`, the permutation of `sg m k` swaps `k` and `k + 1`. -/
theorem pmn_sg {m k : ℕ} (hk : k < m - 1) : pmn m (sg m k) = Equiv.swap k (k + 1) :=
  braidLift_sg _ _ _ hk

private theorem swap_off (s : ℕ → ℕ) (k : ℕ) {i : ℕ} (hi : i ≠ k + 1) :
    off (fun l => s (Equiv.swap k (k + 1) l)) i = off s i := by
  have h₁ : ∀ i ≤ k, off (fun l => s (Equiv.swap k (k + 1) l)) i = off s i := by
    intro i hi
    apply off_congr
    intro l hl
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · exact h₁ i (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = k + 2 + j := ⟨i - (k + 2), by omega⟩
    clear h hi
    induction j with
    | zero =>
      rw [Nat.add_zero, off_succ, off_succ, off_succ, off_succ, h₁ k le_rfl,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    | succ j ih =>
      rw [← Nat.add_assoc, off_succ, off_succ, ih,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- Every braid on `m` strands can be realised on `m` blocks of sizes totalling `n`, with source
sizes permuted by the braid. -/
theorem exists_cable {m : ℕ} (u : BraidGroup m) (s : ℕ → ℕ) (hs : off s m = n) :
    ∃ a : BraidGroup n, ∀ x, act n a (cab n m (fun l => s (pmn m u l)) x) =
    cab n m s (act m u x) := by
  have gen : ∀ k, k < m - 1 → ∀ s : ℕ → ℕ, off s m = n → ∃ a : BraidGroup n, ∀ x,
      act n a (cab n m (fun l => s (Equiv.swap k (k + 1) l)) x) = cab n m s (act m (sg m k) x) := by
    intro k hk s hs
    have hk2 := off_mono s (show k + 1 + 1 ≤ m by omega)
    rw [off_succ, off_succ] at hk2
    obtain ⟨a, h₁, h₂, h₃⟩ := cross_blocks (n := n) (off s k) (s k) (s (k + 1)) (by omega)
    refine ⟨a, fun x => ?_⟩
    have : (act n a).toMonoidHom.comp (cab n m (fun l => s (Equiv.swap k (k + 1) l))) =
        (cab n m s).comp (act m (sg m k)).toMonoidHom := by
      apply hom_ext_gx
      intro i hi
      change act n a (cab n m _ (gx m i)) = cab n m s (act m (sg m k) (gx m i))
      rw [cab_gx hi, act_sg_gx hk]
      by_cases e₁ : i = k
      · rw [ite_eq_left e₁, e₁, swap_off s k (by omega), Equiv.swap_apply_left, h₁, map_mul,
        map_mul,
          map_inv, cab_gx (by omega), cab_gx (by omega), off_succ]
      · by_cases e₂ : i = k + 1
        · have e₃ : off (fun l => s (Equiv.swap k (k + 1) l)) (k + 1) = off s k + s (k + 1) := by
            rw [off_succ, swap_off s k (by omega), Equiv.swap_apply_left]
          rw [ite_eq_right e₁, ite_eq_left e₂, e₂, e₃, Equiv.swap_apply_right, h₂,
            cab_gx (by omega)]
        · rw [ite_eq_right e₁, ite_eq_right e₂, swap_off s k e₂,
            Equiv.swap_apply_of_ne_of_ne e₁ e₂, cab_gx hi]
          apply blk_fix
          intro j h₄ h₅
          apply h₃
          rcases Nat.lt_or_ge i k with h | h
          · have := off_lt s h; omega
          · have := off_mono s (show k + 1 + 1 ≤ i by omega)
            rw [off_succ, off_succ] at this; omega
    exact DFunLike.congr_fun this x
  induction u using braid_induction generalizing s with
  | h1 => exact ⟨1, fun x => by rw [act_one, act_one, map_one]; rfl⟩
  | hg k hk u ih =>
    obtain ⟨a₁, h₁⟩ := gen k hk s hs
    obtain ⟨a₂, h₂⟩ :=
      ih (fun l => s (Equiv.swap k (k + 1) l)) (by rw [swap_off s k (by omega)]; exact hs)
    refine ⟨a₁ * a₂, fun x => ?_⟩
    rw [act_mul, act_mul, ← h₁, ← h₂, map_mul, pmn_sg hk]
    rfl
  | hi k hk u ih =>
    have hs' : off (fun l => s (Equiv.swap k (k + 1) l)) m = n := by
      rw [swap_off s k (by omega)]; exact hs
    obtain ⟨a₁, h₁⟩ := gen k hk _ hs'
    obtain ⟨a₂, h₂⟩ := ih _ hs'
    refine ⟨a₁⁻¹ * a₂, fun x => ?_⟩
    have e : (fun l => s (Equiv.swap k (k + 1) (Equiv.swap k (k + 1) l))) = s := by
      funext l; rw [Equiv.swap_apply_self]
    rw [e] at h₁
    have h₃ := h₁ (act m (sg m k)⁻¹ (act m u x))
    rw [act_act_inv, ← h₂] at h₃
    have e₂ : (fun l => s (pmn m ((sg m k)⁻¹ * u) l)) =
        fun l => s (Equiv.swap k (k + 1) (pmn m u l)) := by
      funext l; rw [map_mul, map_inv, pmn_sg hk, Equiv.swap_inv]; rfl
    rw [e₂, act_mul, act_mul, ← h₃, act_inv_act]

/-- A braid sends each generator to a conjugate of the generator given by its permutation. -/
theorem act_gx_perm {m : ℕ} (u : BraidGroup m) {l : ℕ} (hl : l < m) :
    pmn m u l < m ∧ ∃ w, act m u (gx m l) = w * gx m (pmn m u l) * w⁻¹ := by
  induction u using braid_induction with
  | h1 => exact ⟨by rw [map_one]; exact hl, 1, by rw [act_one, map_one]; simp⟩
  | hg k hk u ih =>
    obtain ⟨h₁, w, h₂⟩ := ih
    have e : pmn m (sg m k * u) l = Equiv.swap k (k + 1) (pmn m u l) := by
      rw [map_mul, pmn_sg hk]; rfl
    set t := pmn m u l
    rw [e, act_mul, h₂, map_mul, map_mul, map_inv, act_sg_gx hk]
    by_cases e₁ : t = k
    · rw [ite_eq_left e₁, e₁, Equiv.swap_apply_left]
      exact ⟨by omega, act m (sg m k) w * gx m k, by group⟩
    · by_cases e₂ : t = k + 1
      · rw [ite_eq_right e₁, ite_eq_left e₂, e₂, Equiv.swap_apply_right]
        exact ⟨by omega, _, rfl⟩
      · rw [ite_eq_right e₁, ite_eq_right e₂, Equiv.swap_apply_of_ne_of_ne e₁ e₂]
        exact ⟨h₁, _, rfl⟩
  | hi k hk u ih =>
    obtain ⟨h₁, w, h₂⟩ := ih
    have e : pmn m ((sg m k)⁻¹ * u) l = Equiv.swap k (k + 1) (pmn m u l) := by
      rw [map_mul, map_inv, pmn_sg hk, Equiv.swap_inv]; rfl
    set t := pmn m u l
    rw [e, act_mul, h₂, map_mul, map_mul, map_inv (act m (sg m k)⁻¹), act_sg_inv_gx hk]
    by_cases e₁ : t = k
    · rw [ite_eq_left e₁, e₁, Equiv.swap_apply_left]
      exact ⟨by omega, _, rfl⟩
    · by_cases e₂ : t = k + 1
      · rw [ite_eq_right e₁, ite_eq_left e₂, e₂, Equiv.swap_apply_right]
        exact ⟨by omega, act m (sg m k)⁻¹ w * (gx m (k + 1))⁻¹, by group⟩
      · rw [ite_eq_right e₁, ite_eq_right e₂, Equiv.swap_apply_of_ne_of_ne e₁ e₂]
        exact ⟨h₁, _, rfl⟩

/-- The inverse permutation of a braid preserves the set of its strands. -/
theorem pmn_inv_lt {m : ℕ} (u : BraidGroup m) {l : ℕ} (hl : l < m) : (pmn m u)⁻¹ l < m := by
  rw [← map_inv]; exact (act_gx_perm u⁻¹ hl).1

end MathlibExt.GroupTheory.BraidRoots.Internal
