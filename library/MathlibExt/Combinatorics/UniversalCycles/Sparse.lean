/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Tiles
public import MathlibExt.Combinatorics.UniversalCycles.Degree
public import MathlibExt.Combinatorics.UniversalCycles.CommonNeighbors
import Mathlib.Tactic.Ring

/-!
# A deterministic sparse spanning closed tight walk

The tile width is one modulo twice the uniformity. Adding empty tiles chooses the desired
length residue without perturbing a single prescribed tuple. The budgets for filling are
geometric in a fixed fraction of the alphabet size. The last budget depends only on the
uniformity, not on the alphabet size or the chosen residue.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem budgets (k r a Z : ℕ) : ∃ B N : ℕ, ∀ n ≥ N, ∃ q : ℕ,
    0 < n ∧ k ≤ B ∧ 0 < q ∧
    (k * k) * (k * k) + k * 2 ^ r * (2 * k * q + 2 * B * k) < n ∧
    ∀ j ≤ r, a * Z * n ^ j ≤ 2 * B * q ^ j := by
  let H := k * 2 ^ r
  let A := H * (2 * k) + 1
  let B := a * Z * (2 * A) ^ r + k
  let M := (k * k) * (k * k) + H * (2 * B * k) + 2
  refine ⟨B, M * A, ?_⟩
  intro n hn
  let q := n / A
  have hA : 0 < A := Nat.succ_pos _
  have hq : M ≤ q := (Nat.le_div_iff_mul_le hA).mpr hn
  have hpos : 0 < q := by dsimp [M] at hq; omega
  have hlo := Nat.mul_div_le n A
  change A * q ≤ n at hlo
  have hmiddle : n ≤ (2 * A) * q := by
    have h1 := Nat.div_add_mod n A
    have h2 := Nat.mod_lt n hA
    change A * q + n % A = n at h1
    have h3 : A ≤ A * q := Nat.le_mul_of_pos_right A hpos
    rw [Nat.mul_assoc]
    omega
  refine ⟨q, by dsimp [q] at hpos; by_contra! h; simp_all, Nat.le_add_left _ _, hpos, ?_, ?_⟩
  · calc
      _ = H * (2 * k) * q + ((k * k) * (k * k) + H * (2 * B * k)) := by dsimp [H]; ring
      _ < H * (2 * k) * q + q := Nat.add_lt_add_left (by dsimp [M] at hq; omega) _
      _ = A * q := by dsimp [A]; ring
      _ ≤ n := hlo
  · intro j hj
    have hcoef : a * Z * (2 * A) ^ j ≤ 2 * B := calc
      _ ≤ a * Z * (2 * A) ^ r := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) hj)
      _ ≤ _ := by dsimp [B]; omega
    calc
      _ ≤ a * Z * ((2 * A) * q) ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmiddle _)
      _ = (a * Z * (2 * A) ^ j) * q ^ j := by rw [mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hcoef

private theorem tile_number (k n E r : ℕ) (hk : 0 < k) (hn : 0 < n) (hE : E ≤ n ^ r) :
    ∃ m : ℕ, 0 < m ∧ E ≤ m ∧ m ≤ (6 * k + r ^ r) * n ^ r ∧
      m * (4 * k + 1) ≡ n.choose k [MOD 2 * k] := by
  let m := 2 * k * (E + 1) + n.choose k % (2 * k)
  have hmod := Nat.mod_lt (n.choose k) (by omega : 0 < 2 * k)
  have hbig : E + 1 ≤ 2 * k * (E + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hn' := Nat.one_le_pow r n hn
  refine ⟨m, by dsimp [m]; omega, by dsimp [m]; omega, ?_, ?_⟩
  · calc
      m ≤ 2 * k * (E + 1) + 2 * k := Nat.add_le_add_left hmod.le _
      _ = 2 * k * (E + 2) := by ring
      _ ≤ 2 * k * (3 * n ^ r) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * k * n ^ r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · change (m * (4 * k + 1)) % (2 * k) = _
    rw [show m * (4 * k + 1) = (2 * k) * (2 * m) + m by ring, Nat.mul_add_mod]
    dsimp only [m]
    rw [Nat.mul_add_mod, Nat.mod_mod]

/-- **Sparse spanning closed tight walk.** For each $k\ge3$ there are constants $C,N$ such
that for each $n\ge N$ there is a cyclic word on $n$ letters of length $p>k$ congruent to
$\binom nk$ modulo $2k$. It contains every ordered tuple of $k-1$ distinct letters. Its
length-$k$ windows have distinct entries and pairwise distinct underlying sets. Each
$(k-1)$-set belongs to at most $C$ of these windows. If $R$ consists of all the unused
$k$-sets, then $2k\mid |R|$; whenever $k\mid\binom{n-1}{k-1}$ all vertex degrees in $R$
are divisible by $k$. For every family $T$ of $(k-1)$-sets, at least
$n-|T|(k-1+C)$ vertices extend every member of $T$ by one letter to a member of $R$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: sparse spanning walk;
deterministic construction)][glockJoosKuhnOsthus2020]. -/
public theorem exists_sparse_spanning_walk (k : ℕ) (hk : 3 ≤ k) :
    ∃ C N : ℕ, ∀ n ≥ N, ∃ p : ℕ, ∃ hp : 0 < p, ∃ w : Fin p → Fin n,
      let v := fun (i : Fin p) (j : ℕ) ↦ w ⟨(i.val + j) % p, Nat.mod_lt _ hp⟩
      let edge := fun i : Fin p ↦ Finset.univ.image fun j : Fin k ↦ v i j.val
      let E := Finset.univ.image edge
      let R := (Finset.univ : Finset (Fin n)).powersetCard k \ E
      k < p ∧ p ≡ n.choose k [MOD 2 * k] ∧
      (∀ t : Fin (k - 1) ↪ Fin n, ∃ i, ∀ j, v i j.val = t j) ∧
      (∀ i, Function.Injective fun j : Fin k ↦ v i j.val) ∧ Function.Injective edge ∧
      (∀ s : Finset (Fin n), s.card = k - 1 → (E.filter (s ⊆ ·)).card ≤ C) ∧
      2 * k ∣ R.card ∧ (k ∣ (n - 1).choose (k - 1) → ∀ x, k ∣ (R.filter (x ∈ ·)).card) ∧
      ∀ T : Finset (Finset (Fin n)), (∀ s ∈ T, s.card = k - 1) →
        n - T.card * (k - 1 + C) ≤ (Finset.univ.filter fun x : Fin n ↦
          ∀ s ∈ T, x ∉ s ∧ insert x s ∈ R).card := by
  classical
  let r := k - 1
  let a := 4 * k + 1
  let Z := 6 * k + r ^ r
  obtain ⟨B, N, room⟩ := budgets k r a Z
  refine ⟨2 * B, N, ?_⟩
  intro n hn
  obtain ⟨q, hn', hB, hq, hroom, hscale⟩ := room n hn
  have hkr : k = r + 1 := by dsimp [r]; omega
  let e := (Fintype.equivFin (Fin r ↪ Fin n)).symm
  have hE : Fintype.card (Fin r ↪ Fin n) ≤ n ^ r := by
    simpa using Fintype.card_le_of_injective (fun f : Fin r ↪ Fin n ↦ (f : Fin r → Fin n))
      DFunLike.coe_injective
  obtain ⟨m, hmpos, hem, hm, hmod⟩ := tile_number k n _ r (by omega) hn' hE
  let p := m * a
  have ha : 3 * k ≤ a := by dsimp [a]; omega
  have hp : k < p := lt_of_lt_of_le (by omega : k < a) (Nat.le_mul_of_pos_left a hmpos)
  let inst : NeZero p := ⟨by omega⟩
  let X (i : Fin p) := Finset.univ.image fun j : Fin k ↦ i + Fin.ofNat p j.val
  obtain ⟨D, f, hspan, hnone, hloc, hinit⟩ := exists_tuple_layout hn' (by omega : 0 < r) hkr
    ha e hem hm (Nat.le_add_left _ _) X (fun _ ↦ rfl)
  have bounded (s : Finset (Fin n)) (hs : s.card ≤ r) :=
    (hinit s hs).trans (hscale (r - s.card) (Nat.sub_le _ _))
  obtain ⟨w, hag, hi, hu, hb⟩ := exists_cyclic_completion hkr hp X (fun _ ↦ rfl) hB hq hroom
    D f hnone hloc bounded
  let v (i : Fin p) (j : ℕ) := w (i + Fin.ofNat p j)
  let edge (i : Fin p) := Finset.univ.image fun j : Fin k ↦ v i j.val
  let W := Finset.univ.image edge
  let K := (Finset.univ : Finset (Fin n)).powersetCard k
  have he (i : Fin p) : (X i).image w = edge i := Finset.image_image
  have heinj : Function.Injective edge := fun i j h ↦ hu ((he i).trans (h.trans (he j).symm))
  have hdeg (s : Finset (Fin n)) (hs : s.card = r) : (W.filter (s ⊆ ·)).card ≤ 2 * B := by
    dsimp only [W]
    rw [Finset.filter_image, Finset.card_image_of_injective _ heinj]
    simpa only [he, hs, Nat.sub_self, pow_zero, mul_one] using hb s hs.le
  have hsub : W ⊆ K := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    dsimp only [edge, v]
    rw [Finset.card_image_of_injective _ (hi i)]
    simp
  have htotal : 2 * k ∣ (K \ W).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    simpa [K, W, Finset.card_image_of_injective _ heinj] using hmod.dvd'
  have hstandard (i : Fin p) (j : ℕ) : (⟨(i.val + j) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) =
      i + Fin.ofNat p j := Fin.ext (by rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod])
  refine ⟨p, by omega, w, ?_⟩
  simp only [hstandard]
  refine ⟨hp, hmod, ?_, hi, heinj, hdeg, htotal, ?_, ?_⟩
  · intro t
    obtain ⟨i, ht⟩ := hspan t
    exact ⟨i, fun j ↦ (hag _ (ht j).1).trans (ht j).2⟩
  · intro hd
    exact (residual_divisibility (by omega) w hi heinj hd hmod).2
  · intro T hT
    apply (common_neighbors_after_deletion W T hT (fun s hs ↦ hdeg s (hT s hs))).trans
    apply Finset.card_le_card
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun s hs ↦ ?_⟩
    obtain ⟨hxs, hxW⟩ := (Finset.mem_filter.mp hx).2 s hs
    refine ⟨hxs, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hxW⟩⟩
    rw [Finset.card_insert_of_notMem hxs, hT s hs]
    omega

end MathlibExt.Combinatorics.UniversalCycles
