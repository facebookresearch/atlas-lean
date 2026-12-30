/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Determinantal.SlopeCells
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Forest selection with an enlarged time interval

For a regular finite tile set, fix a coordinate and a sign. Choose a top `J` and remove its
tree and the trees with the same slope on the `D` adjacent intervals on either side. If a
witness `P` at any top in the remaining set and a witness `Q` at `J` in the original set satisfy
`Q.j < P.j` and `|P.freq - Q.freq| ≤ 4 * 2 ^ P.j`, the time centers of `P` and `J` are at least
`D * width J.j` apart.
-/

namespace MathlibExt.Analysis.Determinantal

open MeasureTheory Set
open scoped SchwartzMap

noncomputable section

/-- The integral of `‖f x‖ ^ 2` over the points where `‖f x‖ > b`. -/
@[expose] public def tailEnergy (f : ℝ → ℂ) (b : ℝ) := ∫ x in {x | b < ‖f x‖}, ‖f x‖ ^ 2

private def neighbors (D : ℕ) (J : Top) (l : ℤ) : Top :=
  ⟨J.j, J.n + max (-(D : ℤ)) (min D l), J.θ⟩

private structure Forest (δ M u : ℝ) (T : Finset Tile) (i : Fin 3) (d : Bool) (D : ℕ)
    (n : ℕ) (J : Fin n → Top) (V : Fin n → Finset PacketIndex) : Prop where
  subset : ∀ r, V r ⊆ witnesses δ M u T (J r) i d
  disjoint : Pairwise (fun r t => Disjoint (V r) (V t))
  separated : ∀ r t, ∀ P ∈ V r, ∀ Q ∈ V t, Q.j < P.j → |P.freq - Q.freq| ≤ 4 * 2 ^ P.j →
    D * width (J t).j ≤ |center P.j P.n - center (J t).j (J t).n|

variable {δ M u : ℝ} {T : Finset Tile} {i : Fin 3} {N : ℕ} {K β : ℝ}

open HarmonicAnalysis.DyadicMaximal

private theorem nested_level {j n k m : ℤ}
    (h : dyadicInterval j n ⊆ dyadicInterval k m) : k ≤ j := by
  have hvol : volume (dyadicInterval j n) ≤ volume (dyadicInterval k m) := measure_mono h
  rw [volume_dyadicInterval, volume_dyadicInterval, ENNReal.ofReal_le_ofReal_iff (by positivity),
    inv_le_inv₀ (by positivity) (by positivity)] at hvol
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hvol

private theorem mem_adjacent {D : ℕ} {J : Top} {j n : ℤ} (hj : J.j ≤ j)
    (hclose : |center j n - center J.j J.n| < D * width J.j) :
    ∃ l : ℤ, dyadicInterval j n ⊆ dyadicInterval J.j (neighbors D J l).n := by
  have hmem : center j n ∈ dyadicInterval j n := by
    simp only [center, width, dyadicInterval, mem_Ico, ← div_eq_mul_inv]
    exact ⟨(div_le_div_of_nonneg_right (by linarith) (by positivity)),
      div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  let k := dyadicIndex J.j (center j n)
  have hk : center j n ∈ dyadicInterval J.j k := mem_dyadicInterval_iff.mpr rfl
  have h₁ : (J.n : ℝ) - D ≤ k ∧ (k : ℝ) ≤ J.n + D := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hclose
    obtain ⟨ha, hb⟩ := hk
    rw [div_eq_mul_inv] at ha hb
    simp only [center, width] at hl hr ha hb
    have hp : (0 : ℝ) < (2 ^ J.j : ℝ)⁻¹ := by positivity
    constructor
    · by_contra! hlt
      have hlt' : k + 1 ≤ J.n - D := by
        have hh : k < J.n - D := by exact_mod_cast hlt
        omega
      have hlt'' : (k : ℝ) + 1 ≤ J.n - D := by exact_mod_cast hlt'
      linarith [mul_le_mul_of_nonneg_right hlt'' hp.le]
    · by_contra! hlt
      have hlt' : J.n + D + 1 ≤ k := by
        have hh : J.n + D < k := by exact_mod_cast hlt
        omega
      have hlt'' : (J.n : ℝ) + D + 1 ≤ k := by exact_mod_cast hlt'
      linarith [mul_le_mul_of_nonneg_right hlt'' hp.le]
  have h₂ : J.n - D ≤ k ∧ k ≤ J.n + D := by exact_mod_cast h₁
  refine ⟨k - J.n, ?_⟩
  have he : (neighbors D J (k - J.n)).n = k := by simp only [neighbors]; omega
  rw [he]
  intro y hy
  apply mem_dyadicInterval_iff.mpr
  exact dyadicIndex_eq_of_le hj ((mem_dyadicInterval_iff.mp hy).trans
    (mem_dyadicInterval_iff.mp hmem).symm)

/-- If `Regular δ M u T` holds and `R ⊆ T`, then `R` is regular for the same slope, scale
parameter and grid shift. -/
public theorem Regular.mono (h : Regular δ M u T) {R : Finset Tile} (hR : R ⊆ T) :
    Regular δ M u R :=
  ⟨h.ratio, h.scale, fun z hz => h.resonant z (hR hz),
    fun z hz w hw => h.gap z (hR hz) w (hR hw), fun z hz => h.margin z (hR hz)⟩

private theorem tree_subset {R : Finset Tile} (hR : R ⊆ T) (M u : ℝ) (J : Top) :
    tree M u R J ⊆ tree M u T J := by
  classical
  exact Finset.filter_subset_filter _ hR

private theorem witnesses_subset {R : Finset Tile} (hR : R ⊆ T) (δ M u : ℝ) (J : Top)
    (i : Fin 3) (d : Bool) : witnesses δ M u R J i d ⊆ witnesses δ M u T J i d := by
  classical
  exact Finset.filter_subset_filter _ (Finset.image_subset_image (tree_subset hR M u J))

private theorem close_slope (h : Regular δ M u T) {d : Bool} {J : Top} {z : Tile} (hz : z ∈ T)
    {Q : PacketIndex} (hQ : Q ∈ witnesses δ M u T J i d) (hl : Q.j < z.b.j)
    (hc : |(z.proj i).freq - Q.freq| ≤ 4 * 2 ^ z.b.j) :
    |(z.proj i).freq - direction δ i * J.θ| ≤ 5 * 2 ^ z.b.j := by
  simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at hQ
  obtain ⟨⟨w, ⟨hw, _, hθ⟩, rfl⟩, _⟩ := hQ
  refine (abs_sub_le _ (w.proj i).freq _).trans ?_
  have hgap := h.gap w hw z hz hl
  have hb := (h.control hw i J.θ).1 hθ
  linarith [show (0 : ℝ) < 2 ^ z.b.j by positivity]

-- The number of crossed frequency thresholds is a finite rank on all possible slopes.
-- A close packet of smaller bandwidth strictly raises this rank.
private def crossed (δ : ℝ) (T : Finset Tile) (i : Fin 3) (d : Bool) (J : Top) : Finset Tile :=
  T.filter fun z => (if d then 1 else -1 : ℝ) * ((z.proj i).freq - direction δ i * J.θ) <
    16 * 2 ^ z.b.j

private theorem rank_lt (h : Regular δ M u T) {d : Bool} {J L : Top} {P Q : PacketIndex}
    (hP : P ∈ witnesses δ M u T J i d) (hQ : Q ∈ witnesses δ M u T L i d)
    (hl : Q.j < P.j) (hc : |P.freq - Q.freq| ≤ 4 * 2 ^ P.j) :
    (crossed δ T i d J).card < (crossed δ T i d L).card := by
  simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at hP
  obtain ⟨⟨z, ⟨hz, _⟩, rfl⟩, hfar⟩ := hP
  have hb := close_slope h hz hQ hl hc
  have hs : (if d then 1 else -1 : ℝ) * ((z.proj i).freq - direction δ i * L.θ) <
      16 * 2 ^ z.b.j := by
    obtain ⟨ha, hb⟩ := abs_le.mp hb
    have hp : (0 : ℝ) < 2 ^ z.b.j := by positivity
    split <;> linarith
  change 16 * 2 ^ z.b.j ≤ _ at hfar
  apply Finset.card_lt_card
  simp only [crossed, Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter]
  constructor
  · rintro w ⟨hw, h₁⟩
    exact ⟨hw, by linarith⟩
  · exact fun hsub => (hsub ⟨hz, hs⟩).2.not_ge hfar

private def residual (T : Finset Tile) (M u : ℝ) (D : ℕ) (J : Top) : Finset Tile := by
  classical
  exact T.filter fun z => ¬ ∃ l, z ∈ tree M u T (neighbors D J l)

private theorem avoids {D : ℕ} {J : Top} {z : Tile} (hz : z ∈ residual T M u D J) (l : ℤ) :
    z ∉ tree M u T (neighbors D J l) := by
  classical
  exact fun h => (Finset.mem_filter.mp hz).2 ⟨l, h⟩

private theorem disjoint_residual (h : Regular δ M u T) {D : ℕ} {J L : Top} {d : Bool} :
    Disjoint (witnesses δ M u T J i d) (witnesses δ M u (residual T M u D J) L i d) := by
  classical
  refine Finset.disjoint_left.mpr fun P hP hQ => ?_
  simp only [witnesses, Finset.mem_filter, Finset.mem_image] at hP hQ
  obtain ⟨⟨w, hw, rfl⟩, _⟩ := hP
  obtain ⟨⟨z, hz, he⟩, _⟩ := hQ
  obtain ⟨hwT, ht, hθ⟩ := Finset.mem_filter.mp hw
  have hzR := (Finset.mem_filter.mp hz).1
  have hzT := (Finset.mem_filter.mp hzR).1
  apply avoids hzR 0
  have h₀ : neighbors D J 0 = J := by simp [neighbors]
  rw [h₀]
  refine Finset.mem_filter.mpr ⟨hzT, ?_, (h.cell_eq hzT hwT i he).symm ▸ hθ⟩
  have hj : z.b.j = w.b.j := congrArg PacketIndex.j he
  have hn : z.n = w.n := congrArg PacketIndex.n he
  rwa [hj, hn]

private theorem distance_residual (h : Regular δ M u T) {D : ℕ} {J L : Top} {d : Bool}
    {P Q : PacketIndex} (hP : P ∈ witnesses δ M u (residual T M u D J) L i d)
    (hQ : Q ∈ witnesses δ M u T J i d) (hl : Q.j < P.j)
    (hc : |P.freq - Q.freq| ≤ 4 * 2 ^ P.j) :
    D * width J.j ≤ |center P.j P.n - center J.j J.n| := by
  classical
  simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at hP
  obtain ⟨⟨z, ⟨hz, _⟩, rfl⟩, _⟩ := hP
  have hzT := (Finset.mem_filter.mp hz).1
  have hθ := (h.control hzT i J.θ).2 (close_slope h hzT hQ hl hc)
  have hJ : J.j ≤ Q.j := by
    simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at hQ
    obtain ⟨⟨w, ⟨_, hw, _⟩, rfl⟩, _⟩ := hQ
    exact nested_level hw
  by_contra! hbad
  obtain ⟨l, ht⟩ := mem_adjacent (hJ.trans hl.le) hbad
  exact avoids hz l (Finset.mem_filter.mpr ⟨hzT, ht, hθ⟩)

private theorem prepend (h : Regular δ M u T) {D : ℕ} {J : Top} {d : Bool} {n : ℕ}
    {L : Fin n → Top} {V : Fin n → Finset PacketIndex}
    (hf : Forest δ M u (residual T M u D J) i d D n L V)
    (hm : ∀ r, (crossed δ T i d (L r)).card ≤ (crossed δ T i d J).card) :
    Forest δ M u T i d D (n + 1) (Fin.cons J L) (Fin.cons (witnesses δ M u T J i d) V) := by
  classical
  have hs : residual T M u D J ⊆ T := Finset.filter_subset _ _
  have hV (r : Fin n) := (hf.subset r).trans (witnesses_subset hs δ M u (L r) i d)
  have hd (r : Fin n) : Disjoint (witnesses δ M u T J i d) (V r) :=
    (disjoint_residual h).mono_right (hf.subset r)
  constructor
  · intro r
    cases r using Fin.cases with
    | zero => simp
    | succ r => simpa using hV r
  · intro r t
    cases r using Fin.cases <;> cases t using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact fun ht => (ht rfl).elim
    · exact fun _ => hd _
    · exact fun _ => (hd _).symm
    · exact fun hne => hf.disjoint (fun he => hne (congrArg Fin.succ he))
  · intro r t
    cases r using Fin.cases <;> cases t using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · intro P hP Q hQ hl hc
      exact ((lt_irrefl _) (rank_lt h hP hQ hl hc)).elim
    · intro P hP Q hQ hl hc
      exact ((hm _).not_gt (rank_lt h hP (hV _ hQ) hl hc)).elim
    · intro P hP Q hQ hl hc
      exact distance_residual h (hf.subset _ hP) hQ hl hc
    · exact hf.separated _ _

private theorem select (h : Regular δ M u T) (i : Fin 3) (d : Bool) (D : ℕ)
    (a : PacketIndex → ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (R : Finset Tile) (n : ℕ) (J : Fin n → Top) (V : Fin n → Finset PacketIndex),
      R ⊆ T ∧ Forest δ M u T i d D n J V ∧
      (∀ r, (s / 2) ^ 2 * width (J r).j < ∑ P ∈ V r, a P ^ 2) ∧
      (∀ z ∈ T, z ∉ R → ∃ r l, z ∈ tree M u T (neighbors D (J r) l)) ∧
      ∀ L : Top, ∑ P ∈ witnesses δ M u R L i d, a P ^ 2 ≤ (s / 2) ^ 2 * width L.j := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let bad (J : Top) := (s / 2) ^ 2 * width J.j < ∑ P ∈ witnesses δ M u T J i d, a P ^ 2
    by_cases hbad : ∃ J, bad J
    · let rank (J : Top) := (crossed δ T i d J).card
      let B (k : ℕ) := ∃ J, bad J ∧ rank J = k
      have hr (J : Top) : rank J ≤ T.card := Finset.card_filter_le _ _
      obtain ⟨L, hL⟩ := hbad
      obtain ⟨J, hJ, hmax⟩ := Nat.findGreatest_spec (P := B) (hr L) ⟨L, hL, rfl⟩
      have hne : (witnesses δ M u T J i d).Nonempty := by
        by_contra! he
        have hw : 0 < width J.j := by unfold width; positivity
        unfold bad at hJ
        rw [he, Finset.sum_empty] at hJ
        exact hJ.not_ge (by positivity)
      obtain ⟨P, hP⟩ := hne
      have hsub : residual T M u D J ⊂ T := by
        simp only [witnesses, Finset.mem_filter, Finset.mem_image] at hP
        obtain ⟨⟨z, hz, _⟩, _⟩ := hP
        refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          ⟨z, (Finset.mem_filter.mp hz).1, fun hR => avoids hR 0 ?_⟩
        simpa [neighbors] using hz
      obtain ⟨R, n, Ls, V, hR, hf, hv, hcov, hrest⟩ := ih _ hsub (h.mono hsub.1)
      have hm (r : Fin n) : rank (Ls r) ≤ rank J := by
        rw [hmax]
        refine Nat.le_findGreatest (hr _) ⟨Ls r, ?_, rfl⟩
        apply (hv r).trans_le
        exact Finset.sum_le_sum_of_subset_of_nonneg
          ((hf.subset r).trans (witnesses_subset hsub.1 _ _ _ _ _ _)) (by intros; positivity)
      refine ⟨R, n + 1, Fin.cons J Ls, Fin.cons (witnesses δ M u T J i d) V,
        hR.trans hsub.1, prepend h hf hm, ?_, ?_, hrest⟩
      · intro r
        cases r using Fin.cases with
        | zero => simpa using hJ
        | succ r => simpa using hv r
      · intro z hz hzR
        by_cases hz' : z ∈ residual T M u D J
        · obtain ⟨r, l, ht⟩ := hcov z hz' hzR
          exact ⟨r.succ, l, by simpa using tree_subset hsub.1 M u _ ht⟩
        · have hremoved : ∃ l, z ∈ tree M u T (neighbors D J l) := by
            by_contra hn
            exact hz' (Finset.mem_filter.mpr ⟨hz, hn⟩)
          exact ⟨0, by simpa using hremoved⟩
    · refine ⟨T, 0, Fin.elim0, Fin.elim0, Finset.Subset.refl _,
        ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩,
        fun r => r.elim0, fun z hz hz' => (hz' hz).elim, fun L => ?_⟩
      exact le_of_not_gt fun hL => hbad ⟨L, hL⟩

private def pool {n : ℕ} (V : Fin n → Finset PacketIndex) := Finset.univ.biUnion V

private def shorter (S : Finset PacketIndex) (Q : PacketIndex) :=
  S.filter fun P => Q.j < P.j ∧ |P.freq - Q.freq| ≤ 2 ^ P.j + 2 ^ Q.j

private theorem width_pos (j : ℤ) : 0 < width j := by unfold width; positivity

private theorem width_anti {j k : ℤ} (h : j ≤ k) : width k ≤ width j := by
  unfold width
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact zpow_le_zpow_right₀ (by norm_num) h

private theorem center_dist {j n : ℤ} {x : ℝ} (hx : x ∈ dyadicInterval j n) :
    |center j n - x| ≤ width j / 2 := by
  simp only [dyadicInterval, mem_Ico, div_eq_mul_inv] at hx
  rw [abs_le]
  unfold center width
  constructor <;> linarith

variable {D n : ℕ} {d : Bool} {J : Fin n → Top} {V : Fin n → Finset PacketIndex}

private theorem below (hf : Forest δ M u T i d D n J V) {r : Fin n} {P : PacketIndex}
    (hP : P ∈ V r) : dyadicInterval P.j P.n ⊆ dyadicInterval (J r).j (J r).n := by
  have ht := hf.subset r hP
  simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at ht
  obtain ⟨⟨z, ⟨_, hz, _⟩, rfl⟩, _⟩ := ht
  exact hz

private theorem collision (hf : Forest δ M u T i d D n J V) (hD : 2 ≤ D)
    {P R Q : PacketIndex} {x : ℝ} (hP : P ∈ shorter (pool V) Q) (hR : R ∈ shorter (pool V) Q)
    (hx : x ∈ dyadicInterval P.j P.n) (hy : x ∈ dyadicInterval R.j R.n) : P.j ≤ R.j := by
  simp only [shorter, pool, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    true_and] at hP hR
  obtain ⟨⟨r, hr⟩, hj, hc⟩ := hP
  obtain ⟨⟨t, ht⟩, hk, ha⟩ := hR
  by_contra! hlt
  have hclose : |P.freq - R.freq| ≤ 4 * 2 ^ P.j := by
    have h₁ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt.le
    have h₂ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le
    rw [abs_sub_comm] at ha
    linarith [abs_sub_le P.freq Q.freq R.freq]
  have hsep := hf.separated r t P hr R ht hlt hclose
  have hm := below hf ht
  have hsize := width_anti ((nested_level hm).trans hlt.le)
  have hlow := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D by exact_mod_cast hD)
    (width_pos (J t).j).le
  have hdist := abs_sub_le (center P.j P.n) x (center (J t).j (J t).n)
  rw [abs_sub_comm x] at hdist
  linarith [center_dist hx, center_dist (hm hy), width_pos (J t).j]

private theorem overlap (hf : Forest δ M u T i d D n J V) (hD : 2 ≤ D) (Q : PacketIndex)
    (x : ℝ) : ((shorter (pool V) Q).filter fun P : PacketIndex =>
      dyadicIndex P.j x = P.n).card ≤ 5 := by
  let S := (shorter (pool V) Q).filter fun P : PacketIndex => dyadicIndex P.j x = P.n
  change S.card ≤ 5
  obtain hS | ⟨Z, hZ⟩ := S.eq_empty_or_nonempty
  · simp [hS]
  have he {P R : PacketIndex} (hP : P ∈ S) (hR : R ∈ S) : P.j = R.j := by
    obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hP
    obtain ⟨hr, hy⟩ := Finset.mem_filter.mp hR
    rw [← mem_dyadicInterval_iff] at hx hy
    exact le_antisymm (collision hf hD hp hr hx hy) (collision hf hD hr hp hy hx)
  let k := ⌊Q.freq / 2 ^ Z.j⌋
  have hb : Set.MapsTo PacketIndex.k S (Finset.Icc (k - 2) (k + 2) : Finset ℤ) := by
    intro P hP
    obtain ⟨_, hj, hc⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hP).1
    have ha := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le
    have hz : P.freq = P.k * (2 : ℝ) ^ Z.j := by rw [PacketIndex.freq, he hP hZ]
    rw [hz, he hP hZ, abs_le] at hc
    rw [he hP hZ] at ha
    have hpow : (0 : ℝ) < 2 ^ Z.j := by positivity
    have h₁ : (P.k : ℝ) - 2 ≤ Q.freq / 2 ^ Z.j := (le_div_iff₀ hpow).mpr (by linarith)
    have h₂ : Q.freq / 2 ^ Z.j ≤ (P.k : ℝ) + 2 := (div_le_iff₀ hpow).mpr (by linarith)
    have h₃ : P.k - 2 ≤ k := Int.le_floor.mpr (by push_cast; exact h₁)
    have h₄ : k ≤ P.k + 2 := by exact_mod_cast (Int.floor_le _).trans h₂
    exact Finset.mem_Icc.mpr (by omega)
  refine (Finset.card_le_card_of_injOn PacketIndex.k hb ?_).trans ?_
  · intro P hP R hR heq
    have hj := he hP hR
    have h₁ := (Finset.mem_filter.mp hP).2
    have h₂ := (Finset.mem_filter.mp hR).2
    rw [hj] at h₁
    have hn := h₁.symm.trans h₂
    cases P; cases R
    rw [PacketIndex.mk.injEq]
    exact ⟨hj, hn, heq⟩
  · rw [Int.card_Icc]; omega

private theorem sum_weighted (S : Finset PacketIndex) (C : ℝ)
    (hm : ∀ x : ℝ, ((S.filter fun P => dyadicIndex P.j x = P.n).card : ℝ) ≤ C)
    (a : PacketIndex → ℝ) {g : ℝ → ℝ} (hg : Integrable g) (hg₀ : ∀ x, 0 ≤ g x)
    (ha : ∀ P ∈ S, ∀ x ∈ dyadicInterval P.j P.n, a P ≤ g x) :
    ∑ P ∈ S, width P.j * a P ≤ C * ∫ x, g x := by
  let A (P : PacketIndex) := (dyadicInterval P.j P.n).indicator (fun _ => a P)
  have hA (P : PacketIndex) : Integrable (A P) :=
    (integrableOn_const (volume_dyadicInterval_ne_top P.j P.n)).integrable_indicator
      (measurableSet_dyadicInterval P.j P.n)
  have hI (P : PacketIndex) : width P.j * a P = ∫ x, A P x := by
    unfold A width
    rw [integral_indicator (measurableSet_dyadicInterval P.j P.n), setIntegral_const, Measure.real,
      volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  simp_rw [hI]
  rw [← integral_finsetSum _ (fun P _ => hA P), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ fun P _ => hA P) (hg.const_mul _)
  intro x
  let B := S.filter fun P : PacketIndex => dyadicIndex P.j x = P.n
  calc
    ∑ P ∈ S, A P x = ∑ P ∈ B, a P := by
      classical
      simp [B, A, indicator, mem_dyadicInterval_iff, Finset.sum_filter]
    _ ≤ ∑ _P ∈ B, g x := Finset.sum_le_sum fun P hP => by
      obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hP
      exact ha P hp x (mem_dyadicInterval_iff.mpr hx)
    _ ≤ C * g x := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hm x) (hg₀ x)

private theorem tail_weight {m : ℕ} {A B y : ℝ} (ha : 1 ≤ A)
    (hfar : 1 ≤ B * A) (hy : |y| ≤ 2 * A) :
    1 / A ^ (m + 2) ≤ 5 * B ^ m * (1 + y ^ 2)⁻¹ := by
  have ha' := zero_lt_one.trans_le ha
  have h₁ := one_le_pow₀ hfar (n := m)
  rw [mul_pow] at h₁
  have h₂ : 1 + y ^ 2 ≤ 5 * A ^ 2 := by
    nlinarith [sq_le_sq.mpr (hy.trans (le_abs_self _))]
  rw [pow_add, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine h₂.trans ?_
  convert mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 5 * A ^ 2) using 1 <;> ring

private theorem mixed_weights (hf : Forest δ M u T i d D n J V) (hD : 2 ≤ D)
    {r : Fin n} {Q : PacketIndex} (hQ : Q ∈ V r) (m : ℕ) :
    ∑ P ∈ shorter (pool V) Q, width P.j *
      (1 / (1 + |center P.j P.n - center Q.j Q.n| / width Q.j) ^ (m + 2)) ≤
        25 * Real.pi * width Q.j * (2 * width Q.j / (D * width (J r).j)) ^ m := by
  let c := center Q.j Q.n
  let B := 2 * width Q.j / (D * width (J r).j)
  let g := fun x : ℝ => 5 * B ^ m * (1 + ((x - c) / width Q.j) ^ 2)⁻¹
  have hq := width_pos Q.j
  have ht := width_pos (J r).j
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hb : 0 < B := by unfold B; positivity
  have hg : Integrable g :=
    ((integrable_inv_one_add_sq.comp_div hq.ne').comp_sub_right c).const_mul _
  refine (sum_weighted (shorter (pool V) Q) 5 (fun x => by exact_mod_cast overlap hf hD Q x)
    _ hg (by intro x; unfold g; positivity) ?_).trans ?_
  · intro P hp x hx
    simp only [shorter, pool, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hp
    obtain ⟨⟨t, hP⟩, hj, hc⟩ := hp
    have hd' := hf.separated t r P hP Q hQ hj (by
      linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le,
        show (0 : ℝ) < 2 ^ P.j by positivity])
    have hm := below hf hQ
    have hw := width_anti (nested_level hm)
    have hct : c ∈ dyadicInterval (J r).j (J r).n := hm (by
      simp only [c, center, width, dyadicInterval, mem_Ico, ← div_eq_mul_inv]
      exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
        div_lt_div_of_pos_right (by linarith) (by positivity)⟩)
    have hdist := center_dist hct
    rw [abs_sub_comm] at hdist
    apply tail_weight (by simp [div_nonneg (abs_nonneg _) hq.le])
    · unfold B
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_add, mul_one, mul_div_assoc',
        mul_right_comm, mul_div_cancel_right₀ _ hq.ne']
      change _ ≤ _ + _ * |center P.j P.n - c|
      nlinarith [abs_sub_le (center P.j P.n) c (center (J r).j (J r).n),
        mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D by exact_mod_cast hD) ht.le]
    · rw [abs_div, abs_of_pos hq, mul_add, mul_one, ← mul_div_assoc, add_div' _ _ _ hq.ne',
        div_le_div_iff_of_pos_right hq]
      have hx' := center_dist hx
      rw [abs_sub_comm] at hx'
      change _ ≤ _ + 2 * |center P.j P.n - c|
      linarith [abs_sub_le x (center P.j P.n) c, width_anti hj.le, abs_nonneg (center P.j P.n - c)]
  · unfold g
    rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x / width Q.j) ^ 2)⁻¹),
      Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      smul_eq_mul, abs_of_pos hq]
    unfold B
    exact le_of_eq (by ring)

private theorem scale_large (h : Regular δ M u T) : 1 ≤ M := by
  have hm : 0 < M := pos_of_mul_pos_left (by linarith [h.scale.1] : 0 < M * δ) h.ratio.1.le
  linarith [mul_le_mul_of_nonneg_left h.ratio.2 hm.le, h.scale.1]

private theorem single_scale (h : Regular δ M u T) {L : Top} {S : Finset PacketIndex}
    (hs : S ⊆ witnesses δ M u T L i d) {j : ℤ} (hj : ∀ P ∈ S, P.j = j) :
    ∑ P ∈ S, width P.j ≤ 7 * M * width L.j := by
  let b := ⌈2 * M⌉
  let k := ⌊direction δ i * L.θ / (2 : ℝ) ^ j⌋
  have hm := scale_large h
  have hb : 0 ≤ b := by exact Int.ceil_nonneg (by linarith)
  have hband (P : PacketIndex) (hP : P ∈ S) : P.k ∈ Finset.Icc (k - b) (k + b) := by
    have hh := hs hP
    have hj' := hj P hP
    simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at hh
    obtain ⟨⟨w, ⟨hw, _, hθ⟩, rfl⟩, _⟩ := hh
    have hc := (h.control hw i L.θ).1 hθ
    change w.b.j = j at hj'
    rw [PacketIndex.freq, show (w.proj i).j = j from hj', hj', abs_le] at hc
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have he := mul_le_mul_of_nonneg_right (Int.le_ceil (2 * M)) hp.le
    have h₁ : ((w.proj i).k : ℝ) - b ≤ direction δ i * L.θ / 2 ^ j := by
      apply (le_div_iff₀ hp).mpr
      unfold b; linarith
    have h₂ : direction δ i * L.θ / 2 ^ j ≤ ((w.proj i).k : ℝ) + b := by
      apply (div_le_iff₀ hp).mpr
      unfold b; linarith
    have h₃ : (w.proj i).k - b ≤ k := Int.le_floor.mpr (by push_cast; exact h₁)
    have h₄ : k ≤ (w.proj i).k + b := by exact_mod_cast (Int.floor_le _).trans h₂
    exact Finset.mem_Icc.mpr (by omega)
  have hcard (x : ℝ) : ((S.filter fun P : PacketIndex => dyadicIndex P.j x = P.n).card : ℝ) ≤
      7 * M := by
    let A := S.filter fun P : PacketIndex => dyadicIndex P.j x = P.n
    have hinj : Set.InjOn PacketIndex.k A := by
      intro P hP Q hQ heq
      obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hP
      obtain ⟨hq, hy⟩ := Finset.mem_filter.mp hQ
      have hj' := (hj _ hp).trans (hj _ hq).symm
      rw [hj'] at hx
      have hn := hx.symm.trans hy
      cases P; cases Q; rw [PacketIndex.mk.injEq]; exact ⟨hj', hn, heq⟩
    have hc : A.card ≤ (Finset.Icc (k - b) (k + b)).card :=
      Finset.card_le_card_of_injOn _ (fun P hP => hband P (Finset.mem_filter.mp hP).1) hinj
    rw [Int.card_Icc] at hc
    have ha : (A.card : ℤ) ≤ 2 * b + 1 := by omega
    have ha' : (A.card : ℝ) ≤ 2 * b + 1 := by exact_mod_cast ha
    change (A.card : ℝ) ≤ _
    have hb' : (b : ℝ) < 2 * M + 1 := Int.ceil_lt_add_one _
    linarith
  let g := (dyadicInterval L.j L.n).indicator (fun _ => (1 : ℝ))
  have hg : Integrable g :=
    (integrableOn_const (volume_dyadicInterval_ne_top L.j L.n)).integrable_indicator
      (measurableSet_dyadicInterval L.j L.n)
  have hn : ∀ x, 0 ≤ g x := fun x => indicator_nonneg (fun _ _ => zero_le_one) _
  have he : ∫ x, g x = width L.j := by
    unfold g width
    rw [integral_indicator (measurableSet_dyadicInterval L.j L.n), setIntegral_const,
      Measure.real, volume_dyadicInterval, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      mul_one]
  rw [← he]
  suffices ∑ P ∈ S, width P.j * 1 ≤ 7 * M * ∫ x, g x by simpa using this
  apply sum_weighted S (7 * M) hcard (fun _ => 1) hg hn
  intro P hP x hx
  have ht := hs hP
  simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at ht
  obtain ⟨⟨w, ⟨_, hw, _⟩, rfl⟩, _⟩ := ht
  exact le_of_eq (indicator_of_mem (hw hx) (fun _ => (1 : ℝ))).symm

private theorem packet_level {L : Top} {S : Finset PacketIndex}
    (hs : S ⊆ witnesses δ M u T L i d) {P : PacketIndex} (hP : P ∈ S) : L.j ≤ P.j := by
  have ht := hs hP
  simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at ht
  obtain ⟨⟨w, ⟨_, hw, _⟩, rfl⟩, _⟩ := ht
  exact nested_level hw

private theorem packing (h : Regular δ M u T) {L : Top} {S : Finset PacketIndex}
    (hs : S ⊆ witnesses δ M u T L i d) :
    ∑ P ∈ S, width P.j * (width P.j / width L.j) ≤ 14 * M * width L.j := by
  let depth (P : PacketIndex) := (P.j - L.j).toNat
  have hm := scale_large h
  have hw := width_pos L.j
  have hl (k : ℕ) (P : PacketIndex) (hp : P ∈ S) (hd : depth P = k) : P.j = L.j + k := by
    have hh := packet_level hs hp
    unfold depth at hd
    omega
  have he (k : ℕ) : width (L.j + k) / width L.j = (2 : ℝ)⁻¹ ^ k := by
    unfold width
    rw [zpow_add₀ two_ne_zero, zpow_natCast, inv_pow]
    field_simp
  have hmap : Set.MapsTo depth S (S.image depth) := fun _ hP => Finset.mem_image_of_mem _ hP
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ S.image depth, (7 * M * width L.j) * (2 : ℝ)⁻¹ ^ k := by
      apply Finset.sum_le_sum
      intro k _
      let A := S.filter fun P => depth P = k
      have hj (P) (hp : P ∈ A) := hl k P (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      have hs' : A ⊆ witnesses δ M u T L i d := (Finset.filter_subset _ _).trans hs
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (single_scale h hs' hj) (by positivity))
      rw [Finset.sum_mul]
      apply le_of_eq
      exact Finset.sum_congr rfl fun P hP => by rw [hj P hP, he]
    _ ≤ (7 * M * width L.j) * 2 := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (le_of_eq tsum_geometric_inv_two)
      exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).sum_le_tsum _ (by intros; positivity)
    _ = _ := by ring

private theorem sum_pool {f : PacketIndex → ℝ} (hf : Forest δ M u T i d D n J V) :
    ∑ P ∈ pool V, f P = ∑ r, ∑ P ∈ V r, f P :=
  Finset.sum_biUnion fun _ _ _ _ hrt => hf.disjoint hrt

private theorem mixed_total (h : Regular δ M u T) (hf : Forest δ M u T i d D n J V)
    (hD : 2 ≤ D) {m : ℕ} (hm : m ≠ 0) (hM : M ≤ (D : ℝ) ^ m) :
    ∑ Q ∈ pool V, ∑ P ∈ shorter (pool V) Q, width P.j *
      (1 / (1 + |center P.j P.n - center Q.j Q.n| / width Q.j) ^ (m + 2)) ≤
      350 * Real.pi * 2 ^ m * ∑ r, width (J r).j := by
  rw [sum_pool hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hJ := width_pos (J r).j
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  let C := 25 * Real.pi * (2 / D) ^ m
  calc
    _ ≤ ∑ Q ∈ V r, C * (width Q.j * (width Q.j / width (J r).j)) := by
      apply Finset.sum_le_sum
      intro Q hQ
      apply (mixed_weights hf hD hQ m).trans
      have hw := width_anti (nested_level (below hf hQ))
      have hq := width_pos Q.j
      rw [show 2 * width Q.j / (D * width (J r).j) = 2 / D * (width Q.j / width (J r).j) by ring,
        mul_pow, ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (div_nonneg hq.le hJ.le) ((div_le_one hJ).mpr hw) hm)
        (by positivity : 0 ≤ 25 * Real.pi * width Q.j * (2 / D : ℝ) ^ m)) ?_
      unfold C
      exact le_of_eq (by ring)
    _ ≤ C * (14 * M * width (J r).j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (packing h (hf.subset r)) (by unfold C; positivity)
    _ ≤ C * (14 * (D : ℝ) ^ m * width (J r).j) := by
      have hC : 0 ≤ C := by unfold C; positivity
      gcongr
    _ = _ := by unfold C; rw [div_pow]; field_simp; ring

private theorem absorb (h : Regular δ M u T) (hN : 8 ≤ N) (he : 5 < β * N) :
    M ≤ ((⌈M ^ β⌉₊ + 2 : ℕ) : ℝ) ^ (N - 4) := by
  have hm := scale_large h
  have h₀ : 0 ≤ M := by linarith
  have hβ : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β * N) (by positivity)
  have hx : 1 ≤ β * ((N - 4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 4 ≤ N)]
    have hn : (8 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hn hβ.le]
  calc
    M = M ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ M ^ (β * ((N - 4 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hm hx
    _ = (M ^ β) ^ (N - 4) := Real.rpow_mul_natCast h₀ _ _
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith [Nat.le_ceil (M ^ β)]

private def interaction (W : PacketIndex → 𝓢(ℝ, ℂ)) (c : PacketIndex → ℂ)
    (Q P : PacketIndex) := ‖c P‖ * ‖c Q‖ * ‖pair (W P) (W Q)‖

private theorem gram_sum (W : PacketIndex → 𝓢(ℝ, ℂ)) (c : PacketIndex → ℂ)
    (S : Finset PacketIndex) :
    (∫ x : ℝ, ‖∑ P ∈ S, c P * W P x‖ ^ 2) ≤ ∑ Q ∈ S, ∑ P ∈ S, interaction W c Q P := by
  let A := ∑ P ∈ S, c P • W P
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  have h : inner ℂ (L A) (L A) = ((∫ x : ℝ, ‖∑ P ∈ S, c P * W P x‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ (A.toLp 2 volume) (A.toLp 2 volume) = _
    rw [SchwartzMap.inner_toL2_toL2_eq A A volume, ← integral_complex_ofReal]
    simp only [inner_self_eq_norm_sq_to_K, A, sum_apply, smul_apply, smul_eq_mul,
      Complex.ofReal_pow]
    rfl
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h]
  simp only [A, map_sum, map_smul]
  rw [sum_inner]
  simp only [inner_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  simp only [inner_smul_left, inner_smul_right, L, SchwartzMap.toLpCLM_apply,
    SchwartzMap.inner_toL2_toL2_eq, RCLike.inner_apply, norm_mul, RCLike.norm_conj,
    interaction, pair]
  exact le_of_eq (by ring)

private theorem gram_bound {W : PacketIndex → 𝓢(ℝ, ℂ)} {C : ℝ}
    (hz : ∀ P Q : PacketIndex, 2 ^ P.j + 2 ^ Q.j < |P.freq - Q.freq| → pair (W P) (W Q) = 0)
    (hr : ∀ (P : PacketIndex) (s : Finset PacketIndex), (∀ Q ∈ s, Q.j = P.j) →
      ∑ Q ∈ s, ‖pair (W P) (W Q)‖ ≤ C) (c : PacketIndex → ℂ) (S : Finset PacketIndex) :
    (∫ x : ℝ, ‖∑ P ∈ S, c P * W P x‖ ^ 2) ≤ 2 * (C * ∑ P ∈ S, ‖c P‖ ^ 2 +
      ∑ Q ∈ S, ∑ P ∈ shorter S Q, interaction W c Q P) := by
  have sym (P Q : PacketIndex) : ‖pair (W P) (W Q)‖ = ‖pair (W Q) (W P)‖ := by
    simpa only [SchwartzMap.inner_toL2_toL2_eq, RCLike.inner_apply, pair] using
      (norm_inner_symm (𝕜 := ℂ) ((W Q).toLp 2 volume) ((W P).toLp 2 volume))
  let f (Q P : PacketIndex) :=
    (if P.j = Q.j then ‖c Q‖ ^ 2 * ‖pair (W Q) (W P)‖ else 0) +
    if Q.j < P.j ∧ |P.freq - Q.freq| ≤ 2 ^ P.j + 2 ^ Q.j then interaction W c Q P else 0
  have hpair (Q P : PacketIndex) : interaction W c Q P ≤ f Q P + f P Q := by
    by_cases h : 2 ^ P.j + 2 ^ Q.j < |P.freq - Q.freq|
    · have h₀ := hz P Q h
      have h₁ : ‖pair (W Q) (W P)‖ = 0 := by rw [sym, h₀, norm_zero]
      simp [interaction, f, h₀, h₁]
    have h₀ := not_lt.mp h
    have h₁ : |Q.freq - P.freq| ≤ 2 ^ Q.j + 2 ^ P.j := by rwa [abs_sub_comm, add_comm]
    rcases lt_trichotomy P.j Q.j with hlt | he | hgt
    · simp [f, hlt, hlt.ne, hlt.ne', hlt.not_gt, h₁, interaction, sym Q P, mul_comm]
    · simp only [f, he, lt_self_iff_false, false_and, ite_true, ite_false, add_zero, interaction,
        sym Q P, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖c P‖ - ‖c Q‖)]) (norm_nonneg _)
    · simp [f, hgt, hgt.ne, hgt.ne', hgt.not_gt, h₀]
  have hrow (Q : PacketIndex) : ∑ P ∈ S, f Q P ≤ C * ‖c Q‖ ^ 2 +
      ∑ P ∈ shorter S Q, interaction W c Q P := by
    unfold f shorter
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      mul_comm C]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hr _ _
      (fun _ hp => (Finset.mem_filter.mp hp).2)) (by positivity)) _
  refine (gram_sum W c S).trans ?_
  calc
    _ ≤ ∑ Q ∈ S, ∑ P ∈ S, (f Q P + f P Q) :=
      Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun P _ => hpair Q P
    _ = 2 * ∑ Q ∈ S, ∑ P ∈ S, f Q P := by
      simp only [Finset.sum_add_distrib, two_mul]
      rw [Finset.sum_comm (f := fun Q P => f P Q)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun Q _ => hrow Q

open scoped ComplexConjugate

private theorem pair_integrable {f : ℝ → ℂ} (hf : MemLp f 2) (w : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => f x * conj (w x)) := by
  have hw : MemLp (fun x => conj (w x)) 2 := by
    refine (w.memLp 2 volume).norm.mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun x => by simp
  exact hf.integrable_mul hw

private theorem coeff_duality {f : ℝ → ℂ} (hf : MemLp f 2) (W : PacketIndex → 𝓢(ℝ, ℂ))
    (S : Finset PacketIndex) :
    (∑ P ∈ S, coeff f W P ^ 2) ^ 2 ≤ (∫ x, ‖f x‖ ^ 2) *
      ∫ x, ‖∑ P ∈ S, pair f (W P) * W P x‖ ^ 2 := by
  let g (x : ℝ) := ∑ P ∈ S, pair f (W P) * W P x
  have hg : MemLp g 2 := by
    let A := ∑ P ∈ S, pair f (W P) • W P
    have hg' : g = ⇑A := by ext x; simp [g, A, sum_apply, smul_apply]
    rw [hg']
    exact A.memLp 2 volume
  have hfg : (∫ x, f x * conj (g x)) = ((∑ P ∈ S, coeff f W P ^ 2 : ℝ) : ℂ) := by
    have he (x : ℝ) : f x * conj (g x) =
        ∑ P ∈ S, f x * conj (W P x) * conj (pair f (W P)) := by
      simp only [g, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [he]
    rw [integral_finsetSum _ fun P _ => (pair_integrable hf (W P)).mul_const _]
    push_cast
    apply Finset.sum_congr rfl
    intro P _
    rw [integral_mul_const]
    simpa [coeff, pair, Complex.normSq_eq_norm_sq] using Complex.mul_conj (pair f (W P))
  have hn : (∑ P ∈ S, coeff f W P ^ 2) ≤ ∫ x, ‖f x‖ * ‖g x‖ := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hfg]
    simpa only [norm_mul, RCLike.norm_conj] using
      norm_integral_le_integral_norm (fun x => f x * conj (g x)) (μ := volume)
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := f) (g := g) (μ := volume) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  refine (pow_le_pow_left₀ (by positivity) (hn.trans hh) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

private theorem pair_split {f : ℝ → ℂ} (hf : MemLp f 2) (w : 𝓢(ℝ, ℂ))
    {E : Set ℝ} (hE : MeasurableSet E) :
    pair f w = pair (E.indicator f) w + pair (Eᶜ.indicator f) w := by
  unfold pair
  have hcut (U : Set ℝ) : (fun x => U.indicator f x * conj (w x)) =
      U.indicator (fun x => f x * conj (w x)) := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [hcut E, hcut Eᶜ, integral_indicator hE, integral_indicator hE.compl,
    integral_add_compl hE (pair_integrable hf w)]

private theorem coeff_split {f : ℝ → ℂ} (hf : MemLp f 2) (W : PacketIndex → 𝓢(ℝ, ℂ))
    (S : Finset PacketIndex) {E : Set ℝ} (hE : MeasurableSet E) :
    ∑ P ∈ S, coeff f W P ^ 2 ≤ 2 * ∑ P ∈ S, coeff (E.indicator f) W P ^ 2 +
      2 * ∑ P ∈ S, coeff (Eᶜ.indicator f) W P ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  unfold coeff
  rw [pair_split hf (W P) hE]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖pair (E.indicator f) (W P)‖ - ‖pair (Eᶜ.indicator f) (W P)‖)]

private theorem tree_energy {W : PacketIndex → 𝓢(ℝ, ℂ)} {A : ℝ} {L : Top}
    (h : Regular δ M u T) {f : ℝ → ℂ} (hf : MemLp f 2)
    (hz : ∀ P Q : PacketIndex, 2 ^ P.j + 2 ^ Q.j < |P.freq - Q.freq| → pair (W P) (W Q) = 0)
    (hr : ∀ (P : PacketIndex) (s : Finset PacketIndex), (∀ Q ∈ s, Q.j = P.j) →
      ∑ Q ∈ s, ‖pair (W P) (W Q)‖ ≤ A) :
    ∑ P ∈ witnesses δ M u T L i d, coeff f W P ^ 2 ≤ 2 * A * ∫ x, ‖f x‖ ^ 2 := by
  let S := witnesses δ M u T L i d
  let c (P) := pair f (W P)
  have hzero : ∑ Q ∈ S, ∑ P ∈ shorter S Q, interaction W c Q P = 0 := by
    refine Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun P hP => ?_
    obtain ⟨hp, hj, hc⟩ := Finset.mem_filter.mp hP
    exact (hc.not_gt (h.separation hp hQ hj)).elim
  have hb := gram_bound hz hr c S
  rw [hzero, add_zero] at hb
  have he := (coeff_duality hf W S).trans
    (mul_le_mul_of_nonneg_left hb (integral_nonneg fun x => sq_nonneg _))
  by_cases hpos : 0 < ∑ P ∈ S, coeff f W P ^ 2
  · apply le_of_mul_le_mul_left _ hpos
    unfold coeff at *
    unfold c at he
    linarith only [he]
  exact (not_lt.mp hpos).trans (by
    have hA := hr ⟨0, 0, 0⟩ ∅ (by simp)
    simp at hA
    positivity)

private def region (L : Top) (R : ℝ) : Set ℝ :=
  Icc (center L.j L.n - 2 * R * width L.j) (center L.j L.n + 2 * R * width L.j)

private theorem inside (L : Top) {R : ℝ} (hR : 1 ≤ R) {f : ℝ → ℂ} (hf : MemLp f 2)
    {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) :
    (∫ x, ‖(region L R).indicator f x‖ ^ 2) ≤ 4 * R * width L.j * b ^ 2 := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using hf) (by decide)
  have he : (fun x => ‖(region L R).indicator f x‖ ^ 2) =
      (region L R).indicator (fun x => ‖f x‖ ^ 2) := by
    ext x; by_cases hx : x ∈ region L R <;> simp [hx]
  rw [he, integral_indicator (show MeasurableSet (region L R) from measurableSet_Icc)]
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
    measurableSet_Icc (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)).trans ?_
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  have hw := width_pos L.j
  rw [max_eq_left (by nlinarith)]
  exact le_of_eq (by ring)

private theorem outside_packet (h : Regular δ M u T) {L : Top} {P : PacketIndex}
    (hp : P ∈ witnesses δ M u T L i d) {W : PacketIndex → 𝓢(ℝ, ℂ)} (hw : Adapted N K W)
    (hK : 1 ≤ K) (hN : 8 ≤ N) {R : ℝ} (hR : 1 ≤ R) (hM : M ≤ R ^ (N - 2))
    {f : ℝ → ℂ} {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) :
    coeff ((region L R)ᶜ.indicator f) W P ≤
      Real.pi * b * K * Real.sqrt (width P.j) * (width P.j / width L.j / M) := by
  have hj := packet_level (Finset.Subset.refl _) hp
  have hc : center P.j P.n ∈ dyadicInterval L.j L.n := by
    have hh := hp
    simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at hh
    obtain ⟨⟨z, ⟨_, hz, _⟩, rfl⟩, _⟩ := hh
    apply hz
    simp only [Tile.proj, center, width, dyadicInterval, mem_Ico, ← div_eq_mul_inv]
    exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
      div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  have hm := scale_large h
  have h₁ := width_pos P.j
  have h₂ := width_pos L.j
  have hb₀ := (norm_nonneg _).trans (hb 0)
  let c := center P.j P.n
  let r := width P.j / width L.j / M
  let B := b * (K / Real.sqrt (width P.j)) * r
  have hg := ((integrable_inv_one_add_sq.comp_div h₁.ne').comp_sub_right c).const_mul B
  have hB : 0 ≤ B := by unfold B r; positivity
  refine (norm_integral_le_of_norm_le hg ?_).trans ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ region L R
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx), zero_mul, norm_zero]
      positivity
    rw [indicator_of_mem (mem_compl hx), norm_mul, RCLike.norm_conj]
    have hy : R * width L.j ≤ |x - c| := by
      have hn : 2 * R * width L.j < |x - center L.j L.n| := by
        apply lt_of_not_ge
        intro hle
        rw [abs_le] at hle
        exact hx ⟨by linarith, by linarith⟩
      have hh := center_dist hc
      rw [abs_sub_comm] at hh
      change |c - _| ≤ _ at hh
      nlinarith [abs_sub_le x c (center L.j L.n)]
    let A := 1 + |x - c| / width P.j
    have hA : 1 ≤ A := by unfold A; simp [div_nonneg (abs_nonneg _) h₁.le]
    have hpow : 1 ≤ r * A ^ (N - 2) := by
      have h₀ : R * (width L.j / width P.j) ≤ A := by
        unfold A; rw [← mul_div_assoc]; linarith [div_le_div_of_nonneg_right hy h₁.le]
      have h₃ := pow_le_pow_left₀ (by positivity) h₀ (N - 2)
      rw [mul_pow] at h₃
      have h₄ : M * (width L.j / width P.j) ≤ A ^ (N - 2) := by
        apply le_trans _ h₃
        exact mul_le_mul hM (le_self_pow₀ ((one_le_div h₁).mpr (width_anti hj)) (by omega))
          (by positivity) (by positivity)
      unfold r
      field_simp at h₄ ⊢
      linarith
    have ht : 1 + ((x - c) / width P.j) ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs ((x - c) / width P.j), abs_div, abs_of_pos h₁]
      unfold A; nlinarith [div_nonneg (abs_nonneg (x - c)) h₁.le]
    have hu : 1 + ((x - c) / width P.j) ^ 2 ≤ r * A ^ N := by
      rw [show N = N - 2 + 2 by omega, pow_add, ← mul_assoc]
      exact ht.trans (le_mul_of_one_le_left (by positivity) hpow)
    refine (mul_le_mul (hb x) ((hw P).1 x) (norm_nonneg _) hb₀).trans ?_
    change b * (K / Real.sqrt (width P.j) / A ^ N) ≤ B * (1 + ((x - c) / width P.j) ^ 2)⁻¹
    unfold B
    rw [← mul_div_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      mul_assoc _ r]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x / width P.j) ^ 2)⁻¹),
      Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      smul_eq_mul, abs_of_pos h₁]
    unfold B r
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt h₁.le]

private theorem localized_energy (hβ : 0 < β) (hN : 8 ≤ N) (he : 5 < β * N) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ M u : ℝ} {T : Finset Tile}, Regular δ M u T →
      ∀ (i : Fin 3) (W : PacketIndex → 𝓢(ℝ, ℂ)), Adapted N K W →
      ∀ (f : ℝ → ℂ) (b : ℝ), MemLp f 2 → (∀ x, ‖f x‖ ≤ b) →
        SizeLE δ M u T i (coeff f W) (C * M ^ β * b) := by
  obtain ⟨A, hA, hg⟩ := gram_bounds hN hK
  let C := Real.sqrt (16 * A + 28 * (Real.pi * K) ^ 2)
  have hC : 1 ≤ C := by
    unfold C
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg (Real.pi * K)]
  refine ⟨C, hC, ?_⟩
  intro δ M u T h i W hW f b hf hb
  let R := M ^ β
  have hm := scale_large h
  have hm₀ : 0 < M := by linarith
  have hb₀ := (norm_nonneg _).trans (hb 0)
  have hR : 1 ≤ R := Real.one_le_rpow hm hβ.le
  have hM : M ≤ R ^ (N - 2) := by
    have hex : 1 ≤ β * ((N - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ N)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ N by exact_mod_cast hN) hβ.le]
    calc
      M = M ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ M ^ (β * ((N - 2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hm hex
      _ = R ^ (N - 2) := Real.rpow_mul_natCast hm₀.le _ _
  refine ⟨by positivity, ?_⟩
  intro L d
  let S := witnesses δ M u T L i d
  let U := region L R
  have hU : MeasurableSet U := measurableSet_Icc
  have hw := width_pos L.j
  have hnear : ∑ P ∈ S, coeff (U.indicator f) W P ^ 2 ≤
      2 * A * (4 * R * width L.j * b ^ 2) := by
    refine (tree_energy h (hf.indicator hU.nullMeasurableSet) (fun P => (hg W hW P).1)
      (fun P => (hg W hW P).2.2)).trans ?_
    exact mul_le_mul_of_nonneg_left (inside L hR hf hb) (by positivity)
  have hfar : ∑ P ∈ S, coeff (Uᶜ.indicator f) W P ^ 2 ≤
      (Real.pi * b * K) ^ 2 * (14 * width L.j) := by
    calc
      _ ≤ ∑ P ∈ S, ((Real.pi * b * K) ^ 2 / M) * (width P.j * (width P.j / width L.j)) := by
        apply Finset.sum_le_sum
        intro P hp
        have hp₀ := width_pos P.j
        have hl := width_anti (packet_level (Finset.Subset.refl S) hp)
        have hr : width P.j / width L.j / M ≤ 1 :=
          (div_le_one hm₀).mpr (((div_le_one hw).mpr hl).trans hm)
        apply (pow_le_pow_left₀ (norm_nonneg _)
          (outside_packet h hp hW hK hN hR hM hb) 2).trans
        rw [mul_pow, mul_pow, Real.sq_sqrt hp₀.le]
        apply le_trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) hr
          (show 2 ≠ 0 by decide)) (by positivity))
        exact le_of_eq (by ring)
      _ ≤ ((Real.pi * b * K) ^ 2 / M) * (14 * M * width L.j) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (packing h (Finset.Subset.refl S)) (by positivity)
      _ = _ := by field_simp
  apply (coeff_split hf W S hU).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hnear zero_le_two)
    (mul_le_mul_of_nonneg_left hfar zero_le_two)).trans
  change _ ≤ (C * R * b) ^ 2 * width L.j
  rw [mul_pow (C * R) b, mul_pow C, show C ^ 2 = 16 * A + 28 * (Real.pi * K) ^ 2 from
    Real.sq_sqrt (by positivity)]
  calc
    _ = (16 * A * R + 28 * (Real.pi * K) ^ 2) * b ^ 2 * width L.j := by ring
    _ ≤ _ := by
      gcongr
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))

private theorem synthesis (hN : 8 ≤ N) (he : 5 < β * N) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ M u : ℝ} {T : Finset Tile}, Regular δ M u T →
      ∀ {i d n J V}, Forest δ M u T i d (⌈M ^ β⌉₊ + 2) n J V →
      ∀ W, Adapted N K W → ∀ (s : ℝ) (c : PacketIndex → ℂ),
      (∀ r, ∀ P ∈ V r, ‖c P‖ ≤ s * Real.sqrt (width P.j)) →
      (∀ r, ∑ P ∈ V r, ‖c P‖ ^ 2 ≤ s ^ 2 * width (J r).j) →
      (∫ x : ℝ, ‖∑ r, ∑ P ∈ V r, c P * W P x‖ ^ 2) ≤ C * s ^ 2 * ∑ r, width (J r).j := by
  obtain ⟨A, hA, hg⟩ := gram_bounds hN hK
  let m := N - 4
  let B := 350 * Real.pi * 2 ^ m
  have hB : 0 < B := by unfold B; positivity
  refine ⟨2 * (A + A * B), by nlinarith, ?_⟩
  intro δ M u T h i d n J V hf W hW s c hc hsq
  have h₀ (P) (hp : P ∈ pool V) : ‖c P‖ ≤ s * Real.sqrt (width P.j) := by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hp
    exact hc r P hr
  have h₁ : ∑ Q ∈ pool V, ‖c Q‖ ^ 2 ≤ s ^ 2 * ∑ r, width (J r).j := by
    rw [sum_pool hf, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hsq r
  have h₂ : ∑ Q ∈ pool V, ∑ P ∈ shorter (pool V) Q, interaction W c Q P ≤
      A * s ^ 2 * (B * ∑ r, width (J r).j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mixed_total h hf (by omega) (show m ≠ 0 by unfold m; omega) (absorb h hN he))
      (by positivity : 0 ≤ A * s ^ 2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Q hQ
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro P hP
    obtain ⟨hp, hj, _⟩ := Finset.mem_filter.mp hP
    unfold interaction
    apply (mul_le_mul (mul_le_mul (h₀ P hp) (h₀ Q hQ) (norm_nonneg _)
      ((norm_nonneg _).trans (h₀ P hp))) ((hg W hW P).2.1 Q hj.le)
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (h₀ P hp))
        ((norm_nonneg _).trans (h₀ Q hQ)))).trans
    have hx := width_pos P.j
    have hy := width_pos Q.j
    have hw : Real.sqrt (width P.j) * Real.sqrt (width Q.j) *
        Real.sqrt (width P.j / width Q.j) = width P.j := by
      rw [Real.sqrt_div hx.le, mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.2 hy).ne',
        Real.mul_self_sqrt hx.le]
    rw [show N - 2 = m + 2 by unfold m; omega]
    apply le_of_eq
    linear_combination (A * s ^ 2 / (1 + |center P.j P.n - center Q.j Q.n| /
      width Q.j) ^ (m + 2)) * hw
  have hsum (x : ℝ) : ∑ r, ∑ P ∈ V r, c P * W P x = ∑ P ∈ pool V, c P * W P x := by
    unfold pool
    rw [Finset.sum_biUnion (fun _ _ _ _ hrt => hf.disjoint hrt)]
  simp_rw [hsum]
  refine (gram_bound (W := W) (fun P => (hg W hW P).1) (fun P => (hg W hW P).2.2) c
    (pool V)).trans ?_
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁
    (by linarith : 0 ≤ A)) h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

/-- If `SizeLE δ M u T i a s` holds, `R ⊆ T` and `s ≤ t`, then `t` bounds the size of the same
coefficients on `R` in coordinate `i`. -/
public theorem SizeLE.mono {a : PacketIndex → ℝ} {s t : ℝ} {R : Finset Tile}
    (hs : SizeLE δ M u T i a s) (hr : R ⊆ T) (hst : s ≤ t) : SizeLE δ M u R i a t := by
  refine ⟨hs.1.trans hst, fun L d => ?_⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (witnesses_subset hr δ M u L i d)
    (by intros; positivity)).trans
  exact (hs.2 L d).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hst 2)
    (width_pos _).le)

private theorem high_size {W : PacketIndex → 𝓢(ℝ, ℂ)} {s : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2) {E : Set ℝ} (hE : MeasurableSet E) (ha : SizeLE δ M u T i (coeff f W) s)
    (hb : SizeLE δ M u T i (coeff (Eᶜ.indicator f) W) (s / 8)) :
    SizeLE δ M u T i (coeff (E.indicator f) W) (2 * s) := by
  refine ⟨by linarith [ha.1], fun L d => ?_⟩
  calc
    _ ≤ ∑ P ∈ witnesses δ M u T L i d,
        (2 * coeff f W P ^ 2 + 2 * coeff (Eᶜ.indicator f) W P ^ 2) := by
      apply Finset.sum_le_sum
      intro P _
      unfold coeff
      rw [eq_sub_of_add_eq (pair_split hf (W P) hE).symm]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      nlinarith [sq_nonneg (‖pair f (W P)‖ - ‖pair (Eᶜ.indicator f) (W P)‖)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h₀ := (width_pos L.j).le
      linarith [ha.2 L d, hb.2 L d, mul_nonneg (sq_nonneg s) h₀]

private theorem forest_cost {W : PacketIndex → 𝓢(ℝ, ℂ)} {s A : ℝ} {f : 𝓢(ℝ, ℂ)}
    (h : Regular δ M u T) (hf : Forest δ M u T i d D n J V) (hs : 0 < s) {b : ℝ}
    (ha : SizeLE δ M u T i (coeff f W) s)
    (hb : SizeLE δ M u T i (coeff ({x | b < ‖f x‖}ᶜ.indicator f) W) (s / 8))
    (hv : ∀ r, (s / 2) ^ 2 * width (J r).j < ∑ P ∈ V r, coeff f W P ^ 2)
    (hbound : ∀ (t : ℝ) (c : PacketIndex → ℂ),
      (∀ r, ∀ P ∈ V r, ‖c P‖ ≤ t * Real.sqrt (width P.j)) →
      (∀ r, ∑ P ∈ V r, ‖c P‖ ^ 2 ≤ t ^ 2 * width (J r).j) →
      (∫ x : ℝ, ‖∑ r, ∑ P ∈ V r, c P * W P x‖ ^ 2) ≤ A * t ^ 2 * ∑ r, width (J r).j)
    (hA : 1 ≤ A) :
    (∑ r, width (J r).j) ≤ 1024 * A / s ^ 2 * tailEnergy f b := by
  let E := {x | b < ‖f x‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const f.continuous.norm.measurable
  let g := E.indicator (f : ℝ → ℂ)
  have hsize := high_size (f.memLp 2 volume) hE ha hb
  have hhigh (r : Fin n) : s ^ 2 / 16 * width (J r).j ≤ ∑ P ∈ V r, coeff g W P ^ 2 := by
    have hlow : ∑ P ∈ V r, coeff (Eᶜ.indicator f) W P ^ 2 ≤ (s / 8) ^ 2 * width (J r).j :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hf.subset r) (by intros; positivity)).trans
        (hb.2 (J r) d)
    have hsplit := coeff_split (f.memLp 2 volume) W (V r) hE
    unfold g
    linarith [hv r, mul_nonneg (sq_nonneg s) (width_pos (J r).j).le]
  have hlow : s ^ 2 / 16 * (∑ r, width (J r).j) ≤ ∑ P ∈ pool V, coeff g W P ^ 2 := by
    rw [Finset.mul_sum, sum_pool hf]
    exact Finset.sum_le_sum fun r _ => hhigh r
  have hcoeff (r : Fin n) (P : PacketIndex) (hP : P ∈ V r) :
      coeff g W P ≤ 2 * s * Real.sqrt (width P.j) := by
    have ht := hf.subset r hP
    simp only [witnesses, tree, Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨z, ⟨hz, _⟩, rfl⟩, _⟩ := ht
    exact h.coeff_le hsize hz
  have hsq (r : Fin n) : ∑ P ∈ V r, coeff g W P ^ 2 ≤ (2 * s) ^ 2 * width (J r).j :=
    (Finset.sum_le_sum_of_subset_of_nonneg (hf.subset r) (by intros; positivity)).trans
      (hsize.2 (J r) d)
  have hsyn := hbound (2 * s) (fun P => pair g (W P)) hcoeff hsq
  have hsum (x : ℝ) : ∑ r, ∑ P ∈ V r, pair g (W P) * W P x =
      ∑ P ∈ pool V, pair g (W P) * W P x := by
    unfold pool
    rw [Finset.sum_biUnion (fun _ _ _ _ hrt => hf.disjoint hrt)]
  simp_rw [hsum] at hsyn
  have hid : (∫ x, ‖g x‖ ^ 2) = tailEnergy f b := by
    unfold tailEnergy
    rw [← integral_indicator hE]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [g, hx]
  have he := coeff_duality ((f.memLp 2 volume).indicator hE.nullMeasurableSet) W (pool V)
  have ht : 0 ≤ tailEnergy f b := integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ ∑ r, width (J r).j := Finset.sum_nonneg fun _ _ => (width_pos _).le
  have hh := (pow_le_pow_left₀ (by positivity) hlow 2).trans he
  rw [show (∫ x, ‖E.indicator f x‖ ^ 2) = _ from hid] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left hsyn ht)
  rcases hw.eq_or_lt with heq | hpos
  · rw [← heq]; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hs) hpos)
  linarith only [hu]

private theorem expand_cover {R : Finset Tile} {L : Fin n → Top}
    (hc : ∀ z ∈ T, z ∉ R → ∃ r l, z ∈ tree M u T (neighbors D (L r) l)) :
    ∃ (k : ℕ) (J : Fin k → Top), (∀ z ∈ T, z ∉ R → ∃ r, z ∈ tree M u T (J r)) ∧
      (∑ r, width (J r).j) = (2 * D + 1 : ℝ) * ∑ r, width (L r).j := by
  let e := Fintype.equivFin (Fin n × Fin (2 * D + 1))
  let F (p : Fin n × Fin (2 * D + 1)) := neighbors D (L p.1) ((p.2.val : ℤ) - D)
  refine ⟨_, F ∘ e.symm, ?_, ?_⟩
  · intro z hz hr
    obtain ⟨r, l, h⟩ := hc z hz hr
    let m := max (-(D : ℤ)) (min D l)
    let j : Fin (2 * D + 1) := ⟨(m + D).toNat, by unfold m; omega⟩
    refine ⟨e (r, j), ?_⟩
    rw [Function.comp_apply, e.symm_apply_apply]
    have he : F (r, j) = neighbors D (L r) l := by
      simp only [F, neighbors, j, m]
      congr 2
      omega
    rwa [he]
  · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [F, neighbors, Finset.mul_sum]

private theorem combine_cover {R S : Finset Tile} {m : ℕ} {L : Fin m → Top} {J : Fin n → Top}
    (hR : R ⊆ T) (hc : ∀ z ∈ T, z ∉ R → ∃ r, z ∈ tree M u T (J r))
    (hc' : ∀ z ∈ R, z ∉ S → ∃ r, z ∈ tree M u R (L r)) :
    ∃ (k : ℕ) (H : Fin k → Top), (∀ z ∈ T, z ∉ S → ∃ r, z ∈ tree M u T (H r)) ∧
      (∑ r, width (H r).j) = (∑ r, width (J r).j) + ∑ r, width (L r).j := by
  let e := Fintype.equivFin (Fin n ⊕ Fin m)
  refine ⟨_, Sum.elim J L ∘ e.symm, ?_, ?_⟩
  · intro z hz hs
    by_cases hr : z ∈ R
    · obtain ⟨r, h⟩ := hc' z hr hs
      exact ⟨e (.inr r), by simpa using tree_subset hR M u _ h⟩
    obtain ⟨r, h⟩ := hc z hz hr
    exact ⟨e (.inl r), by simpa using h⟩
  · rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp

/-- Let `β > 0`, `8 ≤ N`, `5 < β * N` and `1 ≤ K`. There is a uniform `C ≥ 1` for all
`Regular δ M u T`, coordinates `i : Fin 3`, packets `W` with `Adapted N K W` and Schwartz
inputs `f`. If `‖f x‖ ≤ b` everywhere, the size of `coeff f W` is at most `C * M ^ β * b`.
Given `s > 0` and `SizeLE δ M u T i (coeff f W) s`, there exist `R ⊆ T`, a natural number `n`
and tops `J r` indexed by `Fin n`. On `R` the coefficients have size at most `s / 2`. Each tile of
`T` outside `R` belongs to the tree in `T` at some `J r`, and the sum of the top widths is at most
`C * M ^ β / s ^ 2 * tailEnergy f (s / (C * M ^ β))`. -/
public theorem forest_bounds (hβ : 0 < β) (hN : 8 ≤ N) (he : 5 < β * N) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ M u : ℝ} {T : Finset Tile}, Regular δ M u T →
      ∀ (i : Fin 3) (W : PacketIndex → 𝓢(ℝ, ℂ)), Adapted N K W → ∀ f : 𝓢(ℝ, ℂ),
      (∀ b : ℝ, (∀ x, ‖f x‖ ≤ b) → SizeLE δ M u T i (coeff f W) (C * M ^ β * b)) ∧
      ∀ s : ℝ, 0 < s → SizeLE δ M u T i (coeff f W) s →
        ∃ (R : Finset Tile) (n : ℕ) (J : Fin n → Top), R ⊆ T ∧
          SizeLE δ M u R i (coeff f W) (s / 2) ∧ (∀ z ∈ T, z ∉ R → ∃ r, z ∈ tree M u T (J r)) ∧
          (∑ r, width (J r).j) ≤ C * M ^ β / s ^ 2 * tailEnergy f (s / (C * M ^ β)) := by
  obtain ⟨A, hA, hsyn⟩ := synthesis hN he hK
  obtain ⟨B, hB, hlocal⟩ := localized_energy hβ hN he hK
  let C := 8 * B + 18432 * A
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C, hC, ?_⟩
  intro δ M u T h i W hW f
  have hm := scale_large h
  have hR := Real.one_le_rpow hm hβ.le
  have hm₀ : 0 < M := by linarith
  constructor
  · intro b hb
    have hb₀ := (norm_nonneg _).trans (hb 0)
    apply (hlocal h i W hW f b (f.memLp 2 volume) hb).mono (Finset.Subset.refl _)
    have hbc : B ≤ C := by unfold C; linarith
    gcongr
  intro s hs hsize
  let b := s / (C * M ^ β)
  let E := {x : ℝ | b < ‖f x‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const f.continuous.norm.measurable
  have hlo : SizeLE δ M u T i (coeff (Eᶜ.indicator f) W) (s / 8) := by
    have hb (x) : ‖Eᶜ.indicator f x‖ ≤ b := by
      by_cases hx : x ∈ E
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hx), norm_zero]
        unfold b; positivity
      rw [indicator_of_mem (mem_compl hx)]
      exact le_of_not_gt hx
    apply (hlocal h i W hW _ b ((f.memLp 2 volume).indicator hE.compl.nullMeasurableSet)
      hb).mono (Finset.Subset.refl _)
    unfold b
    have hbc : 8 * B ≤ C := by unfold C; linarith
    field_simp
    linarith
  let D := ⌈M ^ β⌉₊ + 2
  obtain ⟨R, n, J, V, hsub, hf, hv, hc, hrest⟩ := select h i true D (coeff f W) hs
  have h' := h.mono hsub
  obtain ⟨S, m, L, U, hs', hf', hv', hc', hrest'⟩ := select h' i false D (coeff f W) hs
  have hcost := forest_cost h hf hs hsize hlo hv (hsyn h hf W hW) hA
  have hcost' := forest_cost h' hf' hs (hsize.mono hsub le_rfl) (hlo.mono hsub le_rfl)
    hv' (hsyn h' hf' W hW) hA
  obtain ⟨_, _, hc₁, hw₁⟩ := expand_cover hc
  obtain ⟨_, _, hc₂, hw₂⟩ := expand_cover hc'
  obtain ⟨k, H, hcov, htotal⟩ := combine_cover hsub hc₁ hc₂
  refine ⟨S, k, H, hs'.trans hsub, ⟨by positivity, ?_⟩, hcov, ?_⟩
  · intro Z d
    cases d
    · exact hrest' Z
    · refine le_trans ?_ (hrest Z)
      exact Finset.sum_le_sum_of_subset_of_nonneg (witnesses_subset hs' _ _ _ _ _ _)
        (by intros; positivity)
  rw [htotal, hw₁, hw₂, ← mul_add]
  have hD : (2 * D + 1 : ℝ) ≤ 9 * M ^ β := by
    unfold D
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ M ^ β)]
  have ht : 0 ≤ tailEnergy f b := integral_nonneg fun x => sq_nonneg _
  apply (mul_le_mul hD (add_le_add hcost hcost')
    (add_nonneg (Finset.sum_nonneg fun r _ => (width_pos _).le)
      (Finset.sum_nonneg fun r _ => (width_pos _).le)) (by positivity)).trans
  calc
    _ = 18432 * A * M ^ β / s ^ 2 * tailEnergy f b := by ring
    _ ≤ C * M ^ β / s ^ 2 * tailEnergy f b := by
      have hbound : 18432 * A ≤ C := by unfold C; linarith
      gcongr

end

end MathlibExt.Analysis.Determinantal
