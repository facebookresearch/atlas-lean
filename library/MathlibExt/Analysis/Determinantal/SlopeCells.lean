/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Determinantal.PacketBounds

/-!
# Common slope cells and the tree estimate

Within a regular finite tile set, two tiles with the same packet in any one coordinate have the
same slope cell. The energy for a top, coordinate and sign counts each projected packet in the
witness set once.
-/

namespace MathlibExt.Analysis.Determinantal

open HarmonicAnalysis.DyadicMaximal Set

noncomputable section

@[expose] public section

/-- Necessary bounds on the frequency indices for a nonzero term in the sign multiplier expansion
when `0 < δ ≤ 1`. -/
def Resonant (δ : ℝ) (b : Band) : Prop :=
  |b.k 0 + b.k 1 + b.k 2| ≤ 3 ∧ |(b.k 0 : ℝ) - δ * b.k 1| ∈ Icc (126 : ℝ) 514

/-- Direction of the singular line in the plane of frequency triples. -/
def direction (δ : ℝ) : Fin 3 → ℝ := ![δ, 1, -1 - δ]

/-- A dyadic time interval and a slope. -/
structure Top where
  j : ℤ
  n : ℤ
  θ : ℝ

/-- The shifted grid index `⌊b.k 1 / M - u⌋ + u`. For `M > 0` it gives the left endpoint of the
cell in units of the cell length. -/
def origin (M u : ℝ) (b : Band) : ℝ := ⌊(b.k 1 : ℝ) / M - u⌋ + u

/-- The common cell at the given frequency scale. -/
def cell (M u : ℝ) (b : Band) : Set ℝ :=
  Ico (origin M u b * (M * 2 ^ b.j)) ((origin M u b + 1) * (M * 2 ^ b.j))

/-- A finite set of resonant tiles with `0 < δ ≤ 1` and `65536 ≤ M * δ ≤ 131072`. Distinct
frequency scales differ by a factor of at least `16 * M`. In each coordinate the frequency
center divided by the direction component lies between one eighth and seven eighths of the way
across the cell. -/
structure Regular (δ M u : ℝ) (T : Finset Tile) : Prop where
  ratio : δ ∈ Ioc (0 : ℝ) 1
  scale : M * δ ∈ Icc (65536 : ℝ) 131072
  resonant : ∀ z ∈ T, Resonant δ z.b
  gap : ∀ z ∈ T, ∀ w ∈ T, z.b.j < w.b.j → 16 * M * 2 ^ z.b.j ≤ 2 ^ w.b.j
  margin : ∀ z ∈ T, ∀ i, ((z.b.k i : ℝ) / direction δ i / M - origin M u z.b) ∈
    Icc (1 / 8 : ℝ) (7 / 8)

/-- Tiles in `T` whose time intervals lie in the interval of `J` and whose cells contain the
slope of `J`. -/
def tree (M u : ℝ) (T : Finset Tile) (J : Top) : Finset Tile := by
  classical
  exact T.filter fun z => dyadicInterval z.b.j z.n ⊆ dyadicInterval J.j J.n ∧ J.θ ∈ cell M u z.b

/-- The distinct packets `P` projected from the tree at `J` in coordinate `i` whose frequency
differs from `direction δ i * J.θ` by at least `16 * 2 ^ P.j` on the side selected by `pos`. -/
def witnesses (δ M u : ℝ) (T : Finset Tile) (J : Top) (i : Fin 3) (pos : Bool) :
    Finset PacketIndex := by
  classical
  exact ((tree M u T J).image (Tile.proj i)).filter fun P =>
    16 * 2 ^ P.j ≤ (if pos then 1 else -1 : ℝ) * (P.freq - direction δ i * J.θ)

/-- The bound `s` is nonnegative and, for each top `J` and either sign, the sum of `a P ^ 2`
over the witnesses in coordinate `i` is at most `s ^ 2 * width J.j`. -/
def SizeLE (δ M u : ℝ) (T : Finset Tile) (i : Fin 3) (a : PacketIndex → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ (J : Top) (pos : Bool),
    ∑ P ∈ witnesses δ M u T J i pos, a P ^ 2 ≤ s ^ 2 * width J.j

end

variable {δ M u : ℝ} {T : Finset Tile}

private theorem grid_shift (x : ℝ) : ∃ r : Fin 3,
    x - (⌊x - (r.val / 3 : ℝ)⌋ + (r.val / 3 : ℝ)) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  by_cases h₁ : x - ⌊x⌋ < 1 / 3
  · refine ⟨2, ?_⟩
    have he : ⌊x - 2 / 3⌋ = ⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    norm_num [he]
    constructor <;> linarith
  by_cases h₂ : x - ⌊x⌋ ≤ 2 / 3
  · refine ⟨0, ?_⟩
    simpa using And.intro (not_lt.mp h₁) h₂
  refine ⟨1, ?_⟩
  have he : ⌊x - 1 / 3⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  norm_num [he]
  constructor <;> linarith

private theorem exists_shift (hδ : δ ∈ Ioc (0 : ℝ) 1) (hM : M * δ ∈ Icc (65536 : ℝ) 131072)
    (b : Band) (hb : Resonant δ b) : ∃ r : Fin 3, ∀ i,
    ((b.k i : ℝ) / direction δ i / M - origin M (r.val / 3 : ℝ) b) ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  have hd := hδ.1
  have hm : 0 < M := pos_of_mul_pos_left (by linarith [hM.1] : 0 < M * δ) hd.le
  have hlarge : 65536 ≤ M := by linarith [hM.1, mul_le_mul_of_nonneg_left hδ.2 hm.le]
  have hk : |(b.k 0 : ℝ) + b.k 1 + b.k 2| ≤ 3 := by exact_mod_cast hb.1
  have hx := abs_le.mp hb.2.2
  obtain ⟨r, hr⟩ := grid_shift ((b.k 1 : ℝ) / M)
  refine ⟨r, fun i => ?_⟩
  have hc : |(b.k i : ℝ) / direction δ i - b.k 1| ≤ M / 8 := by
    rw [abs_le]
    fin_cases i
    · change -(M / 8) ≤ (b.k 0 : ℝ) / δ - b.k 1 ∧ (b.k 0 : ℝ) / δ - b.k 1 ≤ M / 8
      rw [le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hd, div_le_iff₀ hd]
      constructor <;> linarith [hM.1]
    · norm_num [direction]; positivity
    · have hneg : -1 - δ < 0 := by linarith
      change -(M / 8) ≤ (b.k 2 : ℝ) / (-1 - δ) - b.k 1 ∧
        (b.k 2 : ℝ) / (-1 - δ) - b.k 1 ≤ M / 8
      rw [le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff_of_neg hneg, div_le_iff_of_neg hneg]
      constructor <;> linarith [hM.1, abs_le.mp hk]
  have hz : |(b.k i : ℝ) / direction δ i / M - (b.k 1 : ℝ) / M| ≤ 1 / 8 := by
    rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm]
    linarith
  unfold origin
  constructor <;> linarith [abs_le.mp hz, hr.1, hr.2]

/-- For every `η > 0` there is a constant `K ≥ 1` such that for `0 < δ ≤ 1` and any finite set
`T` of tiles resonant at `δ`, there exist `n ≤ K * δ ^ (-η)` finite sets `U r` and shifts `u r`.
Each set satisfies `Regular δ (65536 / δ) (u r) (U r)`, and every tile of `T` belongs to some
`U r`. -/
public theorem exists_classes {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ T : Finset Tile, (∀ z ∈ T, Resonant δ z.b) →
      ∃ (n : ℕ) (U : Fin n → Finset Tile) (u : Fin n → ℝ),
        n ≤ K * (δ ^ (-η)) ∧ (∀ r, Regular δ (65536 / δ) (u r) (U r)) ∧
        ∀ z ∈ T, ∃ r, z ∈ U r := by
  classical
  let B : ℝ := 16 * 65536
  have hB : 0 < B := by unfold B; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := B ^ η / η / Real.log 2
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨3 * (C + 1), by linarith, ?_⟩
  intro δ hδ T ht
  have hd := hδ.1
  let M := 65536 / δ
  have hm : 0 < M := by unfold M; positivity
  have hscale : M * δ ∈ Icc (65536 : ℝ) 131072 := by
    unfold M; rw [div_mul_cancel₀ _ hd.ne']; norm_num
  have hlarge : 1 ≤ 16 * M := by
    have := mul_le_mul_of_nonneg_left hδ.2 hm.le
    linarith [hscale.1]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hlarge (by norm_num : (1 : ℝ) < 2)
  have hcount : (n : ℝ) ≤ C * δ ^ (-η) := by
    have h := (Real.log_le_log (by positivity) hn).trans
      (Real.log_le_rpow_div (by positivity) hη)
    rw [Real.log_pow, show 16 * M = B / δ by unfold M B; ring, Real.div_rpow hB.le hd.le] at h
    rw [Real.rpow_neg hd.le]
    unfold C
    field_simp at h ⊢
    linarith
  let I := Fin 3 × Fin (n + 1)
  let e := Fintype.equivFin I
  let u (r : Fin (Fintype.card I)) := ((e.symm r).1.val / 3 : ℝ)
  let U (r : Fin (Fintype.card I)) := T.filter fun z =>
    z.b.j % (n + 1 : ℤ) = ((e.symm r).2.val : ℤ) ∧ ∀ i,
      ((z.b.k i : ℝ) / direction δ i / M - origin M (u r) z.b) ∈ Icc (1 / 8 : ℝ) (7 / 8)
  refine ⟨_, U, u, ?_, ?_, ?_⟩
  · have h₁ : 1 ≤ δ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hδ.2 (by linarith)
    simp only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one]
    linarith
  · intro r
    refine ⟨hδ, hscale, fun z hz => ht z (Finset.mem_filter.mp hz).1, ?_,
      fun _ hz => (Finset.mem_filter.mp hz).2.2⟩
    intro z hz w hw hj
    have he : z.b.j ≡ w.b.j [ZMOD (n + 1 : ℤ)] :=
      (Finset.mem_filter.mp hz).2.1.trans (Finset.mem_filter.mp hw).2.1.symm
    have hgap : (n + 1 : ℤ) ≤ w.b.j - z.b.j :=
      Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp he)
    calc
      _ ≤ (2 : ℝ) ^ (n + 1) * 2 ^ z.b.j := mul_le_mul_of_nonneg_right hn'.le (by positivity)
      _ = (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) + z.b.j) := by rw [zpow_add₀ two_ne_zero, zpow_natCast]
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  · intro z hz
    obtain ⟨r, hr⟩ := exists_shift hδ hscale z.b (ht z hz)
    have h₀ := Int.emod_nonneg z.b.j (by omega : (n + 1 : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos z.b.j (by omega : (0 : ℤ) < n + 1)
    let k : Fin (n + 1) := ⟨(z.b.j % (n + 1 : ℤ)).toNat, by omega⟩
    refine ⟨e (r, k), Finset.mem_filter.mpr ⟨hz, ?_, ?_⟩⟩
    · simp [k, h₀]
    · simpa only [u, Equiv.symm_apply_apply] using hr

/-- If `Regular δ M u T` holds and tiles `z, w ∈ T` have the same projection in coordinate `i`,
their slope cells in the grid with parameters `M, u` coincide. -/
public theorem Regular.cell_eq (h : Regular δ M u T) {z w : Tile} (hz : z ∈ T) (hw : w ∈ T)
    (i : Fin 3) (hp : z.proj i = w.proj i) : cell M u z.b = cell M u w.b := by
  have hj : z.b.j = w.b.j := congrArg PacketIndex.j hp
  have hk : z.b.k i = w.b.k i := congrArg PacketIndex.k hp
  have key (t : Tile) (ht : t ∈ T) :
      origin M u t.b = ⌊(t.b.k i : ℝ) / direction δ i / M - u⌋ + u := by
    obtain ⟨h₁, h₂⟩ := h.margin t ht i
    unfold origin at h₁ h₂ ⊢
    congr 2
    symm
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [cell, cell, key z hz, key w hw, hj, hk]

private theorem scale_pos (h : Regular δ M u T) : 0 < M :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h.scale.1) h.ratio.1.le

private theorem direction_bounds (h : Regular δ M u T) (i : Fin 3) :
    δ ≤ |direction δ i| ∧ |direction δ i| ≤ 2 := by
  obtain ⟨hδ, hδ'⟩ := h.ratio
  fin_cases i <;> norm_num [direction, abs_of_pos hδ, abs_of_neg (show -1 - δ < 0 by linarith)] <;>
    linarith

/-- Assume `Regular δ M u T` and `z ∈ T`. Set `L = 2 ^ z.b.j`. In any coordinate `i`, if `θ`
lies in the cell of `z`, then `(z.proj i).freq` differs from `direction δ i * θ` by at most
`2 * M * L`. A difference of at most `5 * L` implies that `θ` lies in the cell. -/
public theorem Regular.control (h : Regular δ M u T) {z : Tile} (hz : z ∈ T) (i : Fin 3)
    (θ : ℝ) :
    (θ ∈ cell M u z.b → |(z.proj i).freq - direction δ i * θ| ≤ 2 * M * 2 ^ z.b.j) ∧
    (|(z.proj i).freq - direction δ i * θ| ≤ 5 * 2 ^ z.b.j → θ ∈ cell M u z.b) := by
  have hm := scale_pos h
  have hL : (0 : ℝ) < 2 ^ z.b.j := by positivity
  obtain ⟨hd, hd'⟩ := direction_bounds h i
  have hd₀ := h.ratio.1.trans_le hd
  have hd₁ := abs_pos.mp hd₀
  obtain ⟨hl, hu⟩ := h.margin z hz i
  let x := (z.b.k i : ℝ) / direction δ i / M * (M * 2 ^ z.b.j)
  have hx : (z.proj i).freq = direction δ i * x := by
    simp only [PacketIndex.freq, Tile.proj, x]
    field_simp
  have a := mul_le_mul_of_nonneg_right hl (mul_pos hm hL).le
  have b := mul_le_mul_of_nonneg_right hu (mul_pos hm hL).le
  rw [hx, ← mul_sub, abs_mul]
  unfold cell
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [mul_assoc]
    apply mul_le_mul hd' _ (abs_nonneg _) (by norm_num)
    dsimp [x]
    rw [abs_le]
    constructor <;> linarith
  · intro hθ
    have hbig := mul_le_mul_of_nonneg_right (h.scale.1.trans
      (mul_le_mul_of_nonneg_left hd hm.le)) hL.le
    have hsmall : |x - θ| < 1 / 8 * (M * 2 ^ z.b.j) := by
      apply lt_of_mul_lt_mul_left _ hd₀.le
      linarith
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hsmall
    dsimp [x] at h₁ h₂
    constructor <;> linarith

/-- If `Regular δ M u T` and `SizeLE δ M u T i a s` hold, then for every tile `z ∈ T` its
projected coefficient `a (z.proj i)` is at most `s * Real.sqrt (width z.b.j)`. -/
public theorem Regular.coeff_le (h : Regular δ M u T) {i : Fin 3} {a : PacketIndex → ℝ}
    {s : ℝ} (hs : SizeLE δ M u T i a s) {z : Tile} (hz : z ∈ T) :
    a (z.proj i) ≤ s * Real.sqrt (width z.b.j) := by
  classical
  have hm := scale_pos h
  have hl : (0 : ℝ) < 2 ^ z.b.j := by positivity
  let J : Top := ⟨z.b.j, z.n, origin M u z.b * (M * 2 ^ z.b.j)⟩
  have hmem : z ∈ tree M u T J := by
    refine Finset.mem_filter.mpr ⟨hz, Set.Subset.rfl, le_rfl, ?_⟩
    exact mul_lt_mul_of_pos_right (lt_add_one _) (mul_pos hm hl)
  have hd := (direction_bounds h i).1
  have hne := abs_pos.mp (h.ratio.1.trans_le hd)
  let v := (z.b.k i : ℝ) / direction δ i / M - origin M u z.b
  have hv : 1 / 8 ≤ v := (h.margin z hz i).1
  have he : (z.proj i).freq - direction δ i * J.θ = direction δ i * v * (M * 2 ^ z.b.j) := by
    simp only [PacketIndex.freq, Tile.proj, v, J]
    field_simp
  have hfar : 16 * 2 ^ z.b.j ≤ |(z.proj i).freq - direction δ i * J.θ| := by
    rw [he, abs_mul, abs_mul, abs_of_pos (show 0 < v by linarith), abs_of_pos (mul_pos hm hl)]
    have hbig := h.scale.1.trans (mul_le_mul_of_nonneg_left hd hm.le)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul hbig hv (by norm_num)
      (by positivity)) hl.le]
  obtain ⟨d, hd'⟩ : ∃ d : Bool, 16 * 2 ^ z.b.j ≤
      (if d then 1 else -1 : ℝ) * ((z.proj i).freq - direction δ i * J.θ) := by
    rcases le_abs.mp hfar with h₁ | h₂
    · exact ⟨true, by simpa using h₁⟩
    · exact ⟨false, by simpa using h₂⟩
  have hp : z.proj i ∈ witnesses δ M u T J i d :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hmem, hd'⟩
  apply le_of_sq_le_sq _ (mul_nonneg hs.1 (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by unfold width; positivity)]
  exact (Finset.single_le_sum (f := fun P => a P ^ 2) (by intros; positivity) hp).trans
    (hs.2 J d)

/-- Assume `Regular δ M u T`. If packets `P, Q` witness the same top, coordinate and sign in `T`
and `Q.j < P.j`, then their frequency centers are more than `2 ^ P.j + 2 ^ Q.j` apart. -/
public theorem Regular.separation (h : Regular δ M u T) {J : Top} {i : Fin 3} {d : Bool}
    {P Q : PacketIndex} (hP : P ∈ witnesses δ M u T J i d) (hQ : Q ∈ witnesses δ M u T J i d)
    (hPQ : Q.j < P.j) : 2 ^ P.j + 2 ^ Q.j < |P.freq - Q.freq| := by
  simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at hP hQ
  obtain ⟨⟨z, ⟨hz, _⟩, rfl⟩, hfar⟩ := hP
  obtain ⟨⟨w, ⟨hw, _, hθ⟩, rfl⟩, _⟩ := hQ
  have hnear := (h.control hw i J.θ).1 hθ
  have hgap := h.gap w hw z hz hPQ
  have hL := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hPQ.le
  have hpos : (0 : ℝ) < 2 ^ z.b.j := by positivity
  simp only [Tile.proj] at hL hfar ⊢
  have ht := abs_sub_le (z.proj i).freq (w.proj i).freq (direction δ i * J.θ)
  have hlarge : 16 * 2 ^ z.b.j ≤ |(z.proj i).freq - direction δ i * J.θ| := by
    apply hfar.trans
    split
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  change (2 : ℝ) ^ z.b.j + 2 ^ w.b.j < |(z.proj i).freq - (w.proj i).freq|
  linarith

private def far (δ : ℝ) (J : Top) (z : Tile) (k : Fin 3) : Prop :=
  16 * 2 ^ z.b.j ≤ |(z.proj k).freq - direction δ k * J.θ|

private theorem near (δ : ℝ) (J : Top) (z : Tile) (k : Fin 3) (hz : ¬far δ J z k) :
    |(z.b.k k : ℝ) - direction δ k * (J.θ / 2 ^ z.b.j)| < 16 := by
  have hp : (0 : ℝ) < 2 ^ z.b.j := by positivity
  have he : (z.proj k).freq - direction δ k * J.θ =
      ((z.b.k k : ℝ) - direction δ k * (J.θ / 2 ^ z.b.j)) * 2 ^ z.b.j := by
    simp only [PacketIndex.freq, Tile.proj]; field_simp
  unfold far at hz
  rwa [not_le, he, abs_mul, abs_of_pos hp, mul_lt_mul_iff_left₀ hp] at hz

private theorem two_far (h : Regular δ M u T) {J : Top} {z : Tile} (hz : z ∈ tree M u T J) :
    ∃ i : Fin 3, ∀ k ≠ i, 16 * 2 ^ z.b.j ≤ |(z.proj k).freq - direction δ k * J.θ| := by
  classical
  let x (i) := (z.b.k i : ℝ) - direction δ i * (J.θ / 2 ^ z.b.j)
  have hr := h.resonant z (Finset.mem_filter.mp hz).1
  have hsum : |x 0 + x 1 + x 2| ≤ 3 := by
    rw [show x 0 + x 1 + x 2 = (z.b.k 0 : ℝ) + z.b.k 1 + z.b.k 2 by
      simp [x, direction]; ring]
    exact_mod_cast hr.1
  have hgap : 126 ≤ |x 0 - δ * x 1| := by
    rw [show x 0 - δ * x 1 = (z.b.k 0 : ℝ) - δ * z.b.k 1 by simp [x, direction]; ring]
    exact hr.2.1
  have hlarge : 35 < |x 0| ∨ 35 < |x 1| := by
    by_contra! hn
    have ha := abs_sub (x 0) (δ * x 1)
    rw [abs_mul, abs_of_pos h.ratio.1] at ha
    linarith [mul_le_mul_of_nonneg_right h.ratio.2 (abs_nonneg (x 1))]
  have unique (i k : Fin 3) (hi : ¬far δ J z i) (hk : ¬far δ J z k) : i = k := by
    have hu : |x i| < 16 := near _ _ _ _ hi
    have hv : |x k| < 16 := near _ _ _ _ hk
    rw [abs_lt] at hu hv
    rw [abs_le] at hsum
    simp only [lt_abs] at hlarge
    fin_cases i <;> fin_cases k <;> first | rfl | (norm_num at hu hv; grind)
  by_cases hn : ∃ i, ¬far δ J z i
  · obtain ⟨i, hi⟩ := hn
    exact ⟨i, fun k hk => Classical.byContradiction fun hn => hk (unique k i hn hi)⟩
  exact ⟨0, fun k _ => Classical.byContradiction fun hk => hn ⟨k, hk⟩⟩

private def part (δ M u : ℝ) (T : Finset Tile) (J : Top) (i : Fin 3) : Finset Tile := by
  classical
  exact (tree M u T J).filter fun z => (i = 0 ∨ ¬far δ J z i) ∧ ∀ k ≠ i, far δ J z k

private theorem displacement (h : Regular δ M u T) {J : Top} {i k : Fin 3} (hik : i ≠ k)
    {z w : Tile} (hz : z ∈ part δ M u T J i) (hw : w ∈ part δ M u T J i)
    (hh : z.proj k = w.proj k) : |z.b.k i - w.b.k i| ≤ 1034 := by
  classical
  obtain ⟨ht, hi, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨ht', hi', _⟩ := Finset.mem_filter.mp hw
  have hj : z.b.j = w.b.j := congrArg PacketIndex.j hh
  have hk : z.b.k k = w.b.k k := congrArg PacketIndex.k hh
  suffices |(z.b.k i : ℝ) - w.b.k i| ≤ 1034 by exact_mod_cast this
  by_cases h₀ : i = 0
  · subst i
    have ha := h.resonant z (Finset.mem_filter.mp ht).1
    have hb := h.resonant w (Finset.mem_filter.mp ht').1
    have hz' : |(z.b.k 0 : ℝ) + z.b.k 1 + z.b.k 2| ≤ 3 := by exact_mod_cast ha.1
    have hw' : |(w.b.k 0 : ℝ) + w.b.k 1 + w.b.k 2| ≤ 3 := by exact_mod_cast hb.1
    have he₁ := abs_le.mp ha.2.2
    have he₂ := abs_le.mp hb.2.2
    rw [abs_le] at hz' hw' ⊢
    fin_cases k
    · exact (hik rfl).elim
    · change z.b.k 1 = w.b.k 1 at hk
      rw [hk] at he₁
      constructor <;> linarith
    · change z.b.k 2 = w.b.k 2 at hk
      rw [hk] at hz'
      constructor
      · by_contra! hx
        have h₁ : (w.b.k 1 : ℝ) ≤ z.b.k 1 := by linarith
        linarith [mul_le_mul_of_nonneg_left h₁ h.ratio.1.le]
      · by_contra! hx
        have h₁ : (z.b.k 1 : ℝ) ≤ w.b.k 1 := by linarith
        linarith [mul_le_mul_of_nonneg_left h₁ h.ratio.1.le]
  have hx := abs_lt.mp (near _ _ _ _ (hi.resolve_left h₀))
  have hy := abs_lt.mp (near _ _ _ _ (hi'.resolve_left h₀))
  rw [hj] at hx
  rw [abs_le]
  constructor <;> linarith

private theorem multiplicity (h : Regular δ M u T) (J : Top) {i k : Fin 3} (hik : i ≠ k)
    (P : PacketIndex) :
    ((part δ M u T J i).filter fun z => z.proj k = P).card ≤ 14483 := by
  classical
  let S := (part δ M u T J i).filter fun z : Tile => z.proj k = P
  obtain he | ⟨z, hz⟩ := S.eq_empty_or_nonempty
  · change S.card ≤ _; simp [he]
  let f (w : Tile) := (w.b.k i - z.b.k i, w.b.k 0 + w.b.k 1 + w.b.k 2)
  let B := Finset.Icc (-1034 : ℤ) 1034 ×ˢ Finset.Icc (-3 : ℤ) 3
  have hm : Set.MapsTo f S B := by
    intro w hw
    have hw' := Finset.mem_filter.mp hw
    have hz' := Finset.mem_filter.mp hz
    have hd := displacement h hik hw'.1 hz'.1 (hw'.2.trans hz'.2.symm)
    have hr := h.resonant w (Finset.mem_filter.mp (Finset.mem_filter.mp hw'.1).1).1
    change f w ∈ Finset.Icc (-1034 : ℤ) 1034 ×ˢ Finset.Icc (-3 : ℤ) 3
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨abs_le.mp hd, abs_le.mp hr.1⟩
  have hi : Set.InjOn f S := by
    intro v hv w hw he
    have hp := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
    have hj : v.b.j = w.b.j := congrArg PacketIndex.j hp
    have hn : v.n = w.n := congrArg PacketIndex.n hp
    have hk : v.b.k k = w.b.k k := congrArg PacketIndex.k hp
    have hi : v.b.k i = w.b.k i := sub_left_inj.mp (congrArg Prod.fst he)
    have hs : v.b.k 0 + v.b.k 1 + v.b.k 2 = w.b.k 0 + w.b.k 1 + w.b.k 2 := congrArg Prod.snd he
    have ha : v.b.k = w.b.k := by
      funext l
      fin_cases i <;> fin_cases k <;> first | exact (hik rfl).elim | (fin_cases l <;>
        norm_num at hi hk ⊢ <;> omega)
    cases v; cases w
    simp only [Tile.mk.injEq]
    exact ⟨congrArg₂ Band.mk hj ha, hn⟩
  exact (Finset.card_le_card_of_injOn f hm hi).trans (by
    simp only [B, Finset.card_product, Int.card_Icc]; norm_num)

private theorem part_energy (h : Regular δ M u T) (J : Top) {i k : Fin 3} (hik : i ≠ k)
    {a : PacketIndex → ℝ} {s : ℝ} (hs : SizeLE δ M u T k a s) :
    Real.sqrt (∑ z ∈ part δ M u T J i, a (z.proj k) ^ 2) ≤ 200 * s * Real.sqrt (width J.j) := by
  classical
  let S := part δ M u T J i
  let V := S.image (Tile.proj k)
  have hsub : V ⊆ witnesses δ M u T J k true ∪ witnesses δ M u T J k false := by
    intro P hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ht, _, hf⟩ := Finset.mem_filter.mp hz
    have hv := Finset.mem_image_of_mem (Tile.proj k) ht
    apply Finset.mem_union.mpr
    rcases le_abs.mp (hf k (Ne.symm hik)) with h₁ | h₂
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv, by simpa [Tile.proj] using h₁⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv, by simpa [Tile.proj] using h₂⟩)
  have hV : ∑ P ∈ V, a P ^ 2 ≤ 2 * (s ^ 2 * width J.j) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
    rw [two_mul]
    apply le_trans _ (add_le_add (hs.2 J true) (hs.2 J false))
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (by positivity)
  have hw : 0 < width J.j := by unfold width; positivity
  have hs₀ := hs.1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hmap : Set.MapsTo (Tile.proj k) S V := fun _ hz => Finset.mem_image_of_mem _ hz
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ 14483 * ∑ P ∈ V, a P ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro P _
      calc
        _ = ∑ _z ∈ S with _z.proj k = P, a P ^ 2 := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [(Finset.mem_filter.mp hz).2]
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact_mod_cast multiplicity h J hik P
    _ ≤ _ := by
      rw [mul_pow, Real.sq_sqrt hw.le]
      linarith [mul_nonneg (sq_nonneg s) hw.le]

/-- For nonnegative coefficients `a i P`, if every tile in the finite set `T` belongs to some
member of a finite family of finite tile sets `U r`, then `mass a T` is at most the sum of
`mass a (U r)` over the family. -/
public theorem mass_cover {n : ℕ} (T : Finset Tile) (U : Fin n → Finset Tile)
    (a : Fin 3 → PacketIndex → ℝ) (ha : ∀ i P, 0 ≤ a i P)
    (hc : ∀ z ∈ T, ∃ r, z ∈ U r) : mass a T ≤ ∑ r, mass a (U r) := by
  let f (z : Tile) := (∏ i, a i (z.proj i)) / Real.sqrt (width z.b.j)
  have hn (z : Tile) : 0 ≤ f z :=
    div_nonneg (Finset.prod_nonneg (fun _ _ => ha _ _)) (Real.sqrt_nonneg _)
  calc
    mass a T ≤ ∑ z ∈ T, ∑ r : Fin n, if z ∈ U r then f z else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨r, hr⟩ := hc z hz
      simpa only [f, hr, ite_true] using Finset.single_le_sum
        (f := fun r => if z ∈ U r then f z else 0)
        (fun _ _ => ite_nonneg (hn _) le_rfl) (Finset.mem_univ r)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro r _
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hz => (Finset.mem_filter.mp hz).2)
        (fun z _ _ => hn z)

private theorem part_bound (h : Regular δ M u T) (J : Top) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hp : ∀ b : Fin 3 → ℝ, ∏ l, b l = b i * (b j * b k))
    (a : Fin 3 → PacketIndex → ℝ) (s : Fin 3 → ℝ) (ha : ∀ i P, 0 ≤ a i P)
    (hs : ∀ i, SizeLE δ M u T i (a i) (s i)) :
    mass a (part δ M u T J i) ≤ 40000 * width J.j * ∏ l, s l := by
  classical
  have hi := (hs i).1
  have hj := (hs j).1
  let S := part δ M u T J i
  calc
    _ ≤ s i * ∑ z ∈ S, a j (z.proj j) * a k (z.proj k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      have hmem : z ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      rw [hp, div_le_iff₀ (by unfold width; positivity), mul_right_comm (s i)]
      exact mul_le_mul_of_nonneg_right (h.coeff_le (hs i) hmem) (mul_nonneg (ha _ _) (ha _ _))
    _ ≤ s i * ((200 * s j * Real.sqrt (width J.j)) * (200 * s k * Real.sqrt (width J.j))) := by
      apply mul_le_mul_of_nonneg_left _ hi
      apply (Real.sum_mul_le_sqrt_mul_sqrt S (fun z => a j (z.proj j))
        (fun z => a k (z.proj k))).trans
      exact mul_le_mul (part_energy h J hij (hs j)) (part_energy h J hik (hs k))
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [hp]
      have he := Real.sq_sqrt (show 0 ≤ width J.j by unfold width; positivity)
      linear_combination 40000 * s i * s j * s k * he

/-- There exists a constant `C ≥ 1` such that whenever `Regular δ M u T` holds, all coefficients
`a i P` are nonnegative and `SizeLE δ M u T i (a i) (s i)` holds in each coordinate, the mass of
the tree at any top `J` is at most `C * width J.j * ∏ i, s i`. -/
public theorem tree_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ M u : ℝ} {T : Finset Tile},
    Regular δ M u T → ∀ (a : Fin 3 → PacketIndex → ℝ) (s : Fin 3 → ℝ),
    (∀ i P, 0 ≤ a i P) → (∀ i, SizeLE δ M u T i (a i) (s i)) →
    ∀ J : Top, mass a (tree M u T J) ≤ C * width J.j * ∏ i, s i := by
  classical
  refine ⟨120000, by norm_num, ?_⟩
  intro δ M u T h a s ha hs J
  have hcov (z) (hz : z ∈ tree M u T J) : ∃ i, z ∈ part δ M u T J i := by
    obtain ⟨i, hi⟩ := two_far h hz
    by_cases hf : far δ J z i
    · refine ⟨0, Finset.mem_filter.mpr ⟨hz, Or.inl rfl, fun k _ => ?_⟩⟩
      by_cases hki : k = i
      · exact hki.symm ▸ hf
      exact hi k hki
    exact ⟨i, Finset.mem_filter.mpr ⟨hz, Or.inr hf, hi⟩⟩
  apply (mass_cover _ _ a ha hcov).trans
  have hb (i : Fin 3) : mass a (part δ M u T J i) ≤ 40000 * width J.j * ∏ l, s l := by
    have hp (b : Fin 3 → ℝ) := Fin.prod_univ_three b
    fin_cases i
    · exact part_bound h J 0 1 2 (by decide) (by decide) (by intro b; rw [hp]; ring) a s ha hs
    · exact part_bound h J 1 0 2 (by decide) (by decide) (by intro b; rw [hp]; ring) a s ha hs
    · exact part_bound h J 2 0 1 (by decide) (by decide) (by intro b; rw [hp]; ring) a s ha hs
  apply (Finset.sum_le_sum (fun i _ => hb i)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end

end MathlibExt.Analysis.Determinantal
