/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.RelevantPairs
public import MathlibExt.Combinatorics.Erdos625.ScrambledGeometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology

private abbrev Blks (n : ℕ) := Finset (Finset (Fin n))
private abbrev F (n : ℕ) (m : Multiset ℕ) := (univ : Finset (Fin n)).profileFamilies m
private abbrev H {n : ℕ} (P : Blks n) (G : SimpleGraph (Fin n)) :=
  ∀ S ∈ P, G.IsIndepSet S ∨ G.IsClique S
private abbrev W {n : ℕ} (b a : ℕ) (m : Multiset ℕ) (G : SimpleGraph (Fin n)) :=
  {P : F n m // H P.val G ∧ passesBlockTests P.val b a G}

private theorem cover {n a b : ℕ} {m : Multiset ℕ} {ι : Type*} (J : Finset ι)
    (R : Blks n → Blks n → Prop) (L : ι → Blks n → Blks n → Prop)
    (h : ∀ (G : SimpleGraph (Fin n)) (P Q : W b a m G), R P.val.val Q.val.val →
      ∃ i ∈ J, L i P.val.val Q.val.val) :
    goodPairMoment n b a m R ≤ ∑ i ∈ J, goodPairMoment n b a m (L i) := by
  classical
  have row (G : SimpleGraph (Fin n)) (P : W b a m G) :
      (Nat.card {Q : W b a m G // R P.val.val Q.val.val} : ℝ) ≤
        ∑ i ∈ J, (Nat.card {Q : W b a m G // L i P.val.val Q.val.val} : ℝ) := by
    let f (Q : {Q : W b a m G // R P.val.val Q.val.val}) :
        Σ i : J, {Q : W b a m G // L i P.val.val Q.val.val} :=
      let h' := h G P Q.val Q.property
      ⟨⟨h'.choose, h'.choose_spec.1⟩, Q.val, h'.choose_spec.2⟩
    have hb := Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext
      (congrArg (fun x : Σ i : J, {Q : W b a m G // L i P.val.val Q.val.val} => x.2.val) he))
    rw [Nat.card_sigma, sum_coe_sort J
      (fun i => Nat.card {Q : W b a m G // L i P.val.val Q.val.val})] at hb
    exact_mod_cast hb
  unfold goodPairMoment; dsimp only
  rw [← Finset.sum_div, Finset.sum_comm (s := J)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun G _ => ?_
  rw [Finset.sum_comm (s := J)]; exact sum_le_sum fun P _ => row G P

private theorem profile_card_bound (n a : ℕ) (m : Multiset ℕ) (hc : m.card ≤ n)
    (ha : ∀ u ∈ m, u ≤ a) : m.powerset.toFinset.card ≤ (n + 1) ^ (a + 1) := by
  let S := m.powerset.toFinset
  have hle (l : S) : l.val ≤ m := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp l.property)
  let f (l : S) (i : Fin (a + 1)) : Fin (n + 1) := ⟨l.val.count i.val, by
    have hb := (Multiset.count_le_card i.val l.val).trans ((Multiset.card_le_card (hle l)).trans hc)
    omega⟩
  have hinj : Function.Injective f := by
    intro l l' he; apply Subtype.ext; apply Multiset.ext.mpr
    intro u
    by_cases hu : u < a + 1
    · exact congrArg Fin.val (congrFun he ⟨u,hu⟩)
    · have h0 (s : S) : s.val.count u = 0 := Multiset.count_eq_zero_of_notMem fun hs =>
        hu (Nat.lt_succ_of_le (ha u (Multiset.mem_of_le (hle s) hs)))
      rw [h0 l, h0 l']
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hinj

/-- **Bounding a restricted residual collision average by its cap.** For two uniform unordered
families of a given profile $r$ on $s$, the average of $1_{g\le h}2^g$ is at most $e^h$ for any
real $h$. With no realizations the empty numerator and the squared index count are both zero;
the normalized weight is then zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6)][heckelPanagiotou2024] for the partition intersections in the overlap
sum. The present cap is a pointwise estimate on residual indices; it does not require goodness. -/
public theorem residual_weight_cap {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V)
    (r : Multiset ℕ) (h : ℝ) :
    residualPairWeight s r (fun P Q => (jointPairCount P Q : ℝ) ≤ h) ≤ exp h := by
  classical
  let I := s.profileFamilies r
  let w (p : I × I) := if (jointPairCount p.1.val p.2.val : ℝ) ≤ h then
    (2 : ℝ) ^ jointPairCount p.1.val p.2.val else 0
  have hp (p : I × I) : w p ≤ exp h := by
    dsimp only [w]; split_ifs with h₁
    · rw [← exp_log (by positivity : 0 < (2 : ℝ) ^ _), log_pow, exp_le_exp]
      have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
      nlinarith only [h₁, mul_le_mul_of_nonneg_left hlog
        (Nat.cast_nonneg (α := ℝ) (jointPairCount p.1.val p.2.val))]
    · exact (exp_pos _).le
  change (∑ p : I × I, w p) / (Nat.card I : ℝ)^2 ≤ _
  by_cases hz : Nat.card I = 0
  · simp only [hz, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero]; exact (exp_pos _).le
  apply (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)))).mpr
  have hsum := sum_le_sum fun p (_ : p ∈ (univ : Finset (I × I))) => hp p
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_prod,
    Nat.cast_mul] at hsum
  exact hsum.trans_eq (by ring)

private abbrev sizeProfile {n : ℕ} (L : Blks n) := L.val.map card
private noncomputable abbrev charge (n b a s : ℕ) :=
  (s / b) * (2 * (a - b) + 2).choose 2 + 2 * ⌊(log n)^3⌋₊ * (a + 1).choose 2
private abbrev index (m : Multiset ℕ) (v : ℕ) :=
  m.powerset.toFinset.filter (fun l => (m-l).sum ≤ v)
private noncomputable abbrev layer {n : ℕ} (b a : ℕ) (m l : Multiset ℕ) :=
  commonProfileRegion (n := n) l (fun A B => (jointPairCount A B : ℝ) ≤ charge n b a (m - l).sum)

private theorem cover_volume {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (P : F n m) :
    P.val.biUnion id = univ := by
  apply eq_univ_of_card
  rw [card_biUnion P.property.2.2, Fintype.card_fin]
  exact (congrArg Multiset.sum P.property.1).trans hm

private theorem common_size {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (P Q : F n m) :
    let L := P.val ∩ Q.val
    let l := sizeProfile L
    l ≤ m ∧ (m-l).sum = outsideCommon P.val Q.val ∧
      (∑ S ∈ P.val \ L, S.card) = (m-l).sum := by
  intro L l
  have hL : L ⊆ P.val := inter_subset_left
  have hl : l ≤ m := P.property.1 ▸ Multiset.map_le_map (Finset.val_le_iff.mpr hL)
  have hadd := congrArg Multiset.sum (add_tsub_cancel_of_le hl)
  rw [Multiset.sum_add, hm] at hadd
  have he : (L.biUnion id).card = l.sum := card_biUnion (P.property.2.2.subset hL)
  have hs : ∑ S ∈ P.val, S.card = n := (congrArg Multiset.sum P.property.1).trans hm
  have hl' : (∑ S ∈ L, S.card) = l.sum := rfl
  have hx := Finset.sum_sdiff (f := Finset.card) hL
  rw [hl', hs] at hx
  change l ≤ m ∧ (m-l).sum = n - (L.biUnion id).card ∧ _
  rw [he]; exact ⟨hl, by omega, by omega⟩

private theorem cover_near {n a b : ℕ} (m : Multiset ℕ) (hm : m.sum = n)
    (hb : 2 * (2 * (a - b) + 2) < b) (hs : ∀ u ∈ m, b ≤ u ∧ u ≤ a) (v : ℕ) :
    goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ v) ≤
      ∑ l ∈ index m v, goodPairMoment n b a m (layer b a m l) := by
  apply cover
  intro G P Q hv
  let L := P.val.val ∩ Q.val.val
  let l := sizeProfile L
  obtain ⟨hle, hvol, hsum⟩ := common_size hm P.val Q.val
  refine ⟨l, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hle),
    hvol ▸ hv⟩, rfl, ?_⟩
  have hsize (U : W b a m G) (S : Finset (Fin n)) (hS : S ∈ U.val.val) :
      b ≤ S.card ∧ S.card ≤ a ∧ (G.IsIndepSet S ∨ G.IsClique S) := by
    have hmem := U.val.property.1 ▸ Multiset.mem_map_of_mem card hS
    exact ⟨(hs _ hmem).1, (hs _ hmem).2, U.property.1 S hS⟩
  have h := good_residual_collisions P.val.val Q.val.val (P.val.val \ L) G hb P.val.property.2.2
    (cover_volume hm P.val) Q.val.property.2.2 (cover_volume hm Q.val) (hsize P) (hsize Q)
    P.property.2 Q.property.2 sdiff_subset (fun S hS hQ => (mem_sdiff.mp hS).2
      (mem_inter.mpr ⟨(mem_sdiff.mp hS).1,hQ⟩))
  have hsub : jointPairCount (P.val.val \ L) (Q.val.val \ L) ≤
      jointPairCount (P.val.val \ L) Q.val.val := by
    exact sum_le_sum fun S _ =>
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  rw [hsum] at h
  exact_mod_cast hsub.trans h

private theorem bound_near {n a b v : ℕ} (m : Multiset ℕ) (hm : m.sum = n) (h0 : 0 ∉ m)
    (hb : 2 * (2 * (a - b) + 2) < b) (hs : ∀ u ∈ m, b ≤ u ∧ u ≤ a)
    (hhalf : ((2 : ℝ) ^ m.card * profileMean n m) / 2 ≤ goodProfileMean n b a m) :
    goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ v) / (goodProfileMean n b a m)^2 ≤
      ∑ l ∈ index m v, 4 * exp (charge n b a (m-l).sum) *
        ((profileMarkings l (m-l) : ℝ)^2 / (2^l.card * profileMean n l)) := by
  have h := div_le_div_of_nonneg_right (cover_near m hm hb hs v)
    (sq_nonneg (goodProfileMean n b a m))
  apply h.trans
  rw [sum_div]
  apply sum_le_sum; intro l hl
  have hle := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp (mem_filter.mp hl).1)
  let r := m - l
  have he : l + r = m := add_tsub_cancel_of_le hle
  have h00 : 0 ∉ l + r := he ▸ h0
  have hfit : l.sum + r.sum ≤ n := ((Multiset.sum_add ..).symm.trans
    ((congrArg Multiset.sum he).trans hm)).le
  let cap := (charge n b a r.sum : ℝ)
  let R (A B : Blks n) := (jointPairCount A B : ℝ) ≤ cap
  have hp := good_common_profile_bound b a l r R (fun h => h00 (Multiset.mem_add.mpr (Or.inl h)))
    (fun h => h00 (Multiset.mem_add.mpr (Or.inr h))) hfit (exp_pos cap).le
    (fun L => residual_weight_cap _ r cap)
  rw [he] at hp
  exact hp.2 hhalf

private noncomputable abbrev X (n : ℕ) := log n
private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev bN (n : ℕ) := aN n - retainedWidth n
private theorem cutoff_geometry : ∀ᶠ n : ℕ in atTop, 1 ≤ X n ∧
    2 * (2 * (aN n - bN n) + 2) < bN n ∧
    ((n + 1 : ℕ) : ℝ) ^ (aN n + 1) ≤ exp (18 * X n ^ 2) ∧
    ∀ s : ℕ, (charge n (bN n) (aN n) s : ℝ) ≤ 1024 * s + 162 * X n ^ 5 := by
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  filter_upwards [hscale, retainedWidth_sublinear (by norm_num : (0 : ℝ) < 16),
    eventually_ge_atTop 2] with n hs hw hn
  let a := aN n
  let b := bN n
  let w := retainedWidth n
  have hX : 1 ≤ X n := hs.2.1
  have hx : 0 < X n := zero_lt_one.trans_le hX
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : 2 / log 2 ≤ (4 : ℝ) := (div_le_iff₀ h2).mpr (by linarith [log_two_gt_d9])
  have hd' : 2 ≤ 2 / log 2 := (le_div_iff₀ h2).mpr (by linarith [log_two_lt_d9])
  have ha : (a : ℝ) ≤ 8 * X n := by
    nlinarith only [hs.2.2.2.2, mul_le_mul_of_nonneg_right hd hx.le]
  have ha' : X n ≤ (a : ℝ) := by
    nlinarith only [hs.2.2.2.1, mul_le_mul_of_nonneg_right hd' hx.le]
  have hw' : 16 * (w + 1) ≤ a := by exact_mod_cast hw
  have hb : a - b = w := by dsimp only [b,bN,a,w] at *; omega
  have hba : a ≤ 2 * b := by dsimp only [b,bN,a,w] at *; omega
  have hq : 1 ≤ sqrt (X n) := by simpa using sqrt_le_sqrt hX
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 8 * sqrt (X n) by positivity)
  change (w : ℝ) < _ at hceil
  have hsqr := sq_sqrt hx.le
  have hwidth : 2 * (w : ℝ) + 2 ≤ 20 * sqrt (X n) := by linarith
  have hwidthsq := pow_le_pow_left₀ (by positivity) hwidth 2
  have hchoose : ((2 * w + 2).choose 2 : ℝ) ≤ 1024 * b := by
    rw [Nat.cast_choose_two]; push_cast
    nlinarith only [hwidthsq, hsqr, ha', (show (a : ℝ) ≤ 2 * b by exact_mod_cast hba),
      Nat.cast_nonneg (α := ℝ) w, hx]
  have halog : log (n + 1 : ℕ) ≤ 2 * X n := by
    have hnum : n + 1 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_left n hn]
    simpa only [log_pow, Nat.cast_ofNat, X] using log_le_log (by positivity : (0 : ℝ) < (n+1 : ℕ))
      (show ((n+1 : ℕ) : ℝ) ≤ (n : ℝ)^2 by exact_mod_cast hnum)
  refine ⟨hX, ?_, ?_, ?_⟩
  · change 2 * (2 * (a-b) + 2) < b; omega
  · rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow, Nat.cast_add, Nat.cast_one]
    nlinarith only [mul_le_mul (show (a : ℝ) + 1 ≤ 9 * X n by linarith) halog
      (log_natCast_nonneg _) (by positivity : 0 ≤ 9 * X n)]
  · intro s
    have hfirst := mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg (α := ℝ) (s / b))
    have hdiv : ((s / b : ℕ) : ℝ) * b ≤ s := by exact_mod_cast Nat.div_mul_le_self s b
    have ha2 := pow_le_pow_left₀ (by positivity : 0 ≤ (a : ℝ) + 1)
      (show (a : ℝ) + 1 ≤ 9 * X n by linarith) 2
    have hch : ((a+1).choose 2 : ℝ) ≤ 81 * X n ^ 2 := by
      rw [Nat.cast_choose_two]; push_cast; nlinarith only [ha2, Nat.cast_nonneg (α := ℝ) a]
    have hfloor := Nat.floor_le (pow_nonneg hx.le 3)
    have hlast := mul_le_mul hfloor hch (Nat.cast_nonneg _) (pow_nonneg hx.le 3)
    change ((s / b * (2 * (a - b) + 2).choose 2 + 2 * ⌊(X n)^3⌋₊ * (a+1).choose 2 : ℕ) : ℝ) ≤ _
    rw [hb]; push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hfirst, hdiv, hlast]

private theorem poly_error {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    log 4 + 18 * X n ^ 2 + 162 * X n ^ 5 ≤ η * n / X n / 2 := by
  have hx := (isLittleO_log_rpow_rpow_atTop (6 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hx.eventually_lt_const (show 0 < η / 400 by positivity), cutoff_geometry,
    eventually_ge_atTop 1] with n h hg hn
  change (log n) ^ (6 : ℝ) / (n : ℝ) ^ (1 : ℝ) < _ at h
  rw [show (log n) ^ (6 : ℝ) = (X n)^6 from rpow_natCast .., rpow_one,
    div_lt_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))] at h
  have h1 : log 4 + 18 * X n ^ 2 + 162 * X n ^ 5 ≤ 200 * X n ^ 5 := by
    linarith only [pow_le_pow_right₀ hg.1 (by decide : 2 ≤ 5), one_le_pow₀ hg.1 (n := 5),
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply h1.trans
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (zero_lt_one.trans_le hg.1)]
  nlinarith only [h]

/-- **Uniform near-complete second-moment bound.** Fix $C,\eta>0$. There is $0<\delta<1$ such
that for all large $n$ the following holds for every complete profile $m$ of deficit budget $C$
with at most $n$ classes of sizes in $[b,a]$, where $a=\lfloor\alpha_0(n)\rfloor$ and
$b=a-\lceil8\sqrt{\log n}\rceil$. Write $U=2^{|m|}M(n,m)$ for the oriented ordinary mean,
and $Z$ for the good cocoloring count. If $U\ge e^{\eta n/\log n}$ and $\mathbb E Z\ge U/2$,
the contribution of all pairs with at most $\delta n$ vertices outside identical blocks to
$\mathbb E Z^2/(\mathbb E Z)^2$ is at most $e^{-\eta n/(2\log n)}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here are for pairs of good homogeneous witnesses in the independent-edge law. -/
public theorem uniform_near_complete_pair_moment {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    ∀ m : Multiset ℕ, hasDeficitBudget n m C → m.card ≤ n → (∀ u ∈ m, b ≤ u ∧ u ≤ a) →
      let U := (2 : ℝ) ^ m.card * profileMean n m
      exp (η * n / log n) ≤ U → U / 2 ≤ goodProfileMean n b a m →
      goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ ⌊δ * n⌋₊) /
          (goodProfileMean n b a m) ^ 2 ≤ exp (-(η * n / log n / 2)) := by
  obtain ⟨δ,hδ,hδ',hf⟩ := common_profile_factors hC (by norm_num : 0 < (1024 : ℝ))
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [hf, cutoff_geometry, poly_error hη] with n hf hg herr
  intro a b m hbud hkn hbounds U hgain hhalf
  have h0 : 0 ∉ m := fun hz => (hbud.2.1 0 hz).1.false
  let v := ⌊δ * (n : ℝ)⌋₊
  let J := index m v
  let x := η * n / log n
  apply (bound_near (v := v) m hbud.1 h0 hg.2.1 hbounds hhalf).trans
  have hpt (l : Multiset ℕ) (hL : l ∈ J) :
      4 * exp (charge n b a (m-l).sum) * ((profileMarkings l (m-l) : ℝ)^2 /
        (2^l.card * profileMean n l)) ≤ 4 * exp (162 * X n ^ 5 - x) := by
    obtain ⟨hl, hres⟩ := mem_filter.mp hL
    have hle := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hl)
    let r := m - l
    have hr : (r.sum : ℝ) ≤ δ * n := ((Nat.cast_le (α := ℝ)).mpr hres).trans
      (Nat.floor_le (by positivity))
    have he : l + r = m := add_tsub_cancel_of_le hle
    have hc := (hf l r (he ▸ hbud) hr).2
    rw [he] at hc
    have hcoef := hc.trans (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos x) hgain)
    rw [← exp_sub] at hcoef
    have hcharge := hg.2.2.2 r.sum
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (mul_le_mul_of_nonneg_left hcoef (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]; linarith only [hcharge]
  have hJ : (J.card : ℝ) ≤ exp (18 * X n ^ 2) := by
    have hh := (card_le_card (filter_subset ..) : J.card ≤ m.powerset.toFinset.card).trans
      (profile_card_bound n a m hkn (fun u hu => (hbounds u hu).2))
    exact (show (J.card : ℝ) ≤ ((n+1 : ℕ) : ℝ) ^ (a+1) by exact_mod_cast hh).trans hg.2.2.1
  apply (sum_le_sum hpt).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ 4 * exp (162 * X n ^ 5 - x))).trans
  rw [← exp_log (by norm_num : (0 : ℝ) < 4), ← exp_add, ← exp_add, exp_le_exp]
  change _ ≤ -(x / 2)
  change log 4 + 18 * X n ^ 2 + 162 * X n ^ 5 ≤ x / 2 at herr
  linarith only [herr]

/-- **Near-complete pairs below both crossings.** For each $j=0,1$ there are constants
$\beta,\eta>0$ and $0<\delta<1$ such that for every large $n$ a complete profile $m$ with $k$
classes satisfies $k\le K_j-\beta n/(\log n)^3$. Write $a=\lfloor\alpha_0(n)\rfloor$ and
$b=a-\lceil8\sqrt{\log n}\rceil$. All sizes lie in $[b,a-j-1]$ and are at least two. Its good
cocoloring count $Z$ has mean at least $e^{\eta n/\log n}/2$. The contribution of all ordered
pairs with at most $\delta n$ vertices outside their identical blocks to
$\mathbb E Z^2/(\mathbb E Z)^2$ is at most $e^{-\eta n/(2\log n)}$, including the diagonal.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here are for pairs of good homogeneous witnesses in the independent-edge law. -/
public theorem near_complete_pair_moment {j : ℕ} (hj : j ≤ 1) : ∃ β η δ : ℝ, 0 < β ∧ 0 < η ∧
    0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    ∃ (k : ℕ) (m : Multiset ℕ), 0 < k ∧ k ≤ n ∧ m.card = k ∧ m.sum = n ∧
      (∀ u ∈ m, 2 ≤ u ∧ b ≤ u ∧ u ≤ a - (j + 1)) ∧
      β * n / (log n) ^ 3 ≤ (threshold n (a - j) : ℝ) - k ∧
      exp (η * n / log n) / 2 ≤ goodProfileMean n b a m ∧
      goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ ⌊δ * n⌋₊) /
          (goodProfileMean n b a m) ^ 2 ≤ exp (-(η * n / log n / 2)) := by
  obtain ⟨β, η, C, hβ, hη, hC, hf⟩ := near_complete_profile hj
  obtain ⟨δ, hδ, hδ', hnear⟩ := uniform_near_complete_pair_moment hC hη
  obtain ⟨_, _, _, hprofiles⟩ := hf 1 zero_lt_one
  refine ⟨β, η, δ, hβ, hη, hδ, hδ', ?_⟩
  filter_upwards [hprofiles, hnear] with n hp hn
  intro a b
  obtain ⟨k, m, hk, hkn, hcard, hbudget, hs, hshift, hmean, hgain, hhalf, _⟩ := hp
  have hbounds u (hu : u ∈ m) : b ≤ u ∧ u ≤ a :=
    ⟨(hs u hu).2.1, (hs u hu).2.2.trans (Nat.sub_le ..)⟩
  exact ⟨k, m, hk, hkn, hcard, hbudget.1, hs, hshift, hmean,
    hn m hbudget (hcard ▸ hkn) hbounds hgain hhalf⟩

private theorem residual_sizes {n : ℕ} {m : Multiset ℕ} (P : F n m) {L : Blks n} (hL : L ⊆ P.val) :
    sizeProfile (P.val \ L) = m - sizeProfile L := by
  have hd : Disjoint L (P.val \ L) := disjoint_sdiff
  have hu : L.disjUnion (P.val \ L) hd = P.val := by
    rw [disjUnion_eq_union, union_sdiff_of_subset hL]
  have he := (congrArg sizeProfile hu).trans P.property.1
  change ((L.disjUnion (P.val \ L) hd).val.map card) = m at he
  rw [disjUnion_val, Multiset.map_add] at he
  have hsub := congrArg (fun z => z - sizeProfile L) he
  simpa only [sizeProfile, add_tsub_cancel_left] using hsub

private noncomputable abbrev smallIndex (n : ℕ) (m : Multiset ℕ) :=
  m.powerset.toFinset.filter (fun l => (l.sum : ℝ) * (log n)^3 ≤ n)
private noncomputable abbrev scrambled {n : ℕ} (P Q : Blks n) :=
  (((P ∩ Q).biUnion id).card : ℝ) * (log n)^3 ≤ n
private noncomputable abbrev smallRegion (n : ℕ) (m l : Multiset ℕ) :=
  commonProfileRegion (n := n) l
    (fun A B => blockOverlapHistogram A B ∈ scrambledHistograms n (m-l))

private theorem small_cover : ∀ᶠ n : ℕ in atTop, ∀ m : Multiset ℕ, m.sum = n →
    (∀ u ∈ m, bN n ≤ u ∧ u ≤ phaseCap n - 1) →
    goodPairMoment n (bN n) (aN n) m scrambled ≤
      ∑ l ∈ smallIndex n m, goodPairMoment n (bN n) (aN n) m (smallRegion n m l) := by
  filter_upwards [scrambled_good_admissible] with n hgood
  intro m hm hs; apply cover
  intro G P Q hv
  let L := P.val.val ∩ Q.val.val
  let l := sizeProfile L
  let r := m-l
  have hLP : L ⊆ P.val.val := inter_subset_left
  have hLQ : L ⊆ Q.val.val := inter_subset_right
  have hle : l ≤ m := (common_size hm P.val Q.val).1
  have he : l + r = m := add_tsub_cancel_of_le hle
  have hvolume : (L.biUnion id).card = l.sum := card_biUnion (P.val.property.2.2.subset hLP)
  have hsmall : (l.sum : ℝ) * (log n)^3 ≤ n := by rw [← hvolume]; exact hv
  refine ⟨l, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hle), hsmall⟩,
    rfl, ?_⟩
  have hsize (U : W (bN n) (aN n) m G) (S : Finset (Fin n)) (hS : S ∈ U.val.val) :
      bN n ≤ S.card ∧ S.card ≤ phaseCap n - 1 ∧ (G.IsIndepSet S ∨ G.IsClique S) := by
    have hv' := U.val.property.1 ▸ Multiset.mem_map_of_mem card hS
    exact ⟨(hs _ hv').1, (hs _ hv').2, U.property.1 S hS⟩
  have hs' (U : F n m) (hU : L ⊆ U.val) (S : Finset (Fin n)) (hS : S ∈ U.val \ L) :
      S.card ∈ r := by
    change S.card ∈ m - sizeProfile L
    rw [← residual_sizes U hU]; exact Multiset.mem_map_of_mem card hS
  have hsum : l.sum + r.sum = n :=
    (Multiset.sum_add ..).symm.trans ((congrArg Multiset.sum he).trans hm)
  exact hgood P.val.val Q.val.val (P.val.val \ L) (Q.val.val \ L) G r l.sum
    P.val.property.2.2 (cover_volume hm P.val) Q.val.property.2.2 (cover_volume hm Q.val)
    (hsize P) (hsize Q) P.property.2 Q.property.2 sdiff_subset sdiff_subset
    (fun S hS hQ => (mem_sdiff.mp hS).2 (mem_inter.mpr ⟨(mem_sdiff.mp hS).1, hQ⟩))
    (hs' P.val hLP) (hs' Q.val hLQ) hsum hsmall

/-- **Full scrambled good-pair bound in both phases.** Write $A=\lfloor\alpha_0(n)\rfloor$,
$b=A-\lceil8\sqrt{\log n}\rceil$, and $t$ for the largest allowed size, one below the phase
cutoff. For every sufficiently large $n$ and every complete positive profile $m$ of at most $n$
classes in $[b,t]$, assume its good mean is at least half its unrestricted oriented mean. The
contribution to $\mathbb E Z^2/(\mathbb E Z)^2$ of all ordered good pairs whose identical blocks
cover at most $n/(\log n)^3$ vertices is at most $\exp(m_t^2/\mu_t+1030(\log n)^2)$. Both
the common-profile markings and the full residual histogram weights are summed.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here are for pairs of good homogeneous witnesses in the independent-edge law. -/
public theorem uniform_scrambled_pair_moment : ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∀ m : Multiset ℕ, m.sum = n → m.card ≤ n → 0 ∉ m → (∀ u ∈ m, b ≤ u ∧ u ≤ t) →
      ((2 : ℝ) ^ m.card * profileMean n m) / 2 ≤ goodProfileMean n b a m →
      goodPairMoment n b a m (fun P Q => (((P ∩ Q).biUnion id).card : ℝ) * (log n)^3 ≤ n) /
        (goodProfileMean n b a m)^2 ≤ exp ((m.count t : ℝ)^2 / setMean n t + 1030 * (log n)^2) := by
  filter_upwards [small_cover, scrambled_residual_weight, scrambled_common_profile_sum,
    cutoff_geometry, eventually_ge_atTop 1] with n hcover hweight hsum hg hn
  intro a b t m hm hkn h0 hsize hhalf
  let J := smallIndex n m
  let Z := goodProfileMean n b a m
  let B := exp (1024 * (log n)^2 + 1)
  let f (l : Multiset ℕ) := (profileMarkings l (m-l) : ℝ)^2 / (2^l.card * profileMean n l)
  let E (l : Multiset ℕ) := goodPairMoment n b a m (smallRegion n m l)
  let rate := (m.count t : ℝ)^2 / setMean n t
  have spec (l) (hl : l ∈ J) : l ≤ m ∧ (l.sum : ℝ) * (log n)^3 ≤ n :=
    ⟨Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp (mem_filter.mp hl).1), (mem_filter.mp hl).2⟩
  have one (l) (hl : l ∈ J) : E l / Z^2 ≤ 4 * B * f l := by
    let r := m-l
    have he : l + r = m := add_tsub_cancel_of_le (spec l hl).1
    have hr : r ≤ m := tsub_le_self
    have hfit : l.sum + r.sum = n :=
      (Multiset.sum_add ..).symm.trans ((congrArg Multiset.sum he).trans hm)
    let R (A B' : Blks n) := blockOverlapHistogram A B' ∈ scrambledHistograms n r
    have bound (L : F n l) : residualPairWeight (univ \ L.val.biUnion id) r R ≤ B := by
      have hc : (L.val.biUnion id).card = l.sum := (card_biUnion L.property.2.2).trans
        (congrArg Multiset.sum L.property.1)
      apply hweight _ r _ ((Multiset.card_le_card hr).trans hkn)
        (fun u hu => (hsize u (Multiset.mem_of_le hr hu)).2)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc]; omega
    have h := good_common_profile_bound b a l r R
      (fun hz => h0 (Multiset.mem_of_le (spec l hl).1 hz)) (fun hz => h0 (Multiset.mem_of_le hr hz))
      hfit.le (exp_pos _).le bound
    rw [he] at h; exact h.2 hhalf
  apply (div_le_div_of_nonneg_right (hcover m hm hsize) (sq_nonneg Z)).trans
  rw [sum_div]
  apply (sum_le_sum one).trans
  rw [← Finset.mul_sum]
  have hmarks := hsum m J hm.le hkn h0 hsize spec
  apply (mul_le_mul_of_nonneg_left hmarks (show 0 ≤ 4 * B by dsimp only [B]; positivity)).trans
  change 4 * exp _ * exp (rate + _) ≤ exp (rate + _)
  rw [← exp_log (by norm_num : (0 : ℝ) < 4), ← exp_add, ← exp_add, exp_le_exp]
  have hsmall := rpow_le_one_of_one_le_of_nonpos (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
    (by norm_num : (-1/25 : ℝ) ≤ 0)
  have hlarge := one_le_pow₀ hg.1 (n := 2)
  nlinarith only [hsmall, hlarge, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private noncomputable abbrev crossingData (n j : ℕ) (β η C : ℝ) :=
  ∃ (k : ℕ) (m : Multiset ℕ), 0 < k ∧ k ≤ n ∧ m.card = k ∧ hasDeficitBudget n m C ∧
    (∀ u ∈ m, 2 ≤ u ∧ bN n ≤ u ∧ u ≤ aN n - (j + 1)) ∧
    β * n / (log n)^3 ≤ (threshold n (aN n - j) : ℝ) - k ∧
    exp (η * n / log n) ≤ (2 : ℝ)^m.card * profileMean n m ∧
    ((2 : ℝ)^m.card * profileMean n m) / 2 ≤ goodProfileMean n (bN n) (aN n) m ∧
    j ≤ 1 ∧ hasRoundedLaw n (aN n) (j+1) k m

private theorem data_at_crossing {j : ℕ} (hj : j ≤ 1) : ∃ β η C : ℝ, 0 < β ∧ 0 < η ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, crossingData n j β η C := by
  obtain ⟨β, η, C, hβ, hη, hC, hf⟩ := near_complete_profile hj
  obtain ⟨_, _, _, h⟩ := hf 1 zero_lt_one
  refine ⟨β, η, C, hβ, hη, hC, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨k, m, hk, hkn, hcard, hb, hs, hshift, _, hgain, hhalf, hround, _⟩ := hn
  exact ⟨k, m, hk, hkn, hcard, hb, hs, hshift, hgain, hhalf, hj, hround⟩

/-- **Scrambled and near-complete bounds on the same profiles.** There are $\beta,\eta>0$ and
$0<\delta<1$ such that for every sufficiently large integer $n$, writing $t$ for one below the
phase cutoff and $K$ for the chromatic crossing at that cutoff, one complete profile $m$ of $k$
classes in the retained size window satisfies $k\le K-\beta n/(\log n)^3$. Its good mean is
at least $e^{\eta n/\log n}/2$. Normalized by the square of that mean, the contribution of pairs
with at most $n/(\log n)^3$ common vertices is at most $\exp(m_t^2/\mu_t+1030(\log n)^2)$;
the contribution with at most $\delta n$ vertices outside identical blocks is at most
$\exp(-\eta n/(2\log n))$. These are two restrictions of the same ordered-pair count in the
same graph, not two separate choices of the profile. Its good mean is at least half the oriented
mean. For some $j\le2$ with $\lfloor\alpha_0(n)\rfloor-j=t$, its counts retain their rounded
Gibbs law.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here are for pairs of good homogeneous witnesses in the independent-edge law. -/
public theorem two_range_profile_moments : ∃ β η δ : ℝ, 0 < β ∧ 0 < η ∧ 0 < δ ∧ δ < 1 ∧
    ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∃ (k : ℕ) (m : Multiset ℕ), 0 < k ∧ k ≤ n ∧ m.card = k ∧ m.sum = n ∧
      (∀ u ∈ m, 2 ≤ u ∧ b ≤ u ∧ u ≤ t) ∧
      β * n / (log n)^3 ≤ (threshold n (phaseCap n) : ℝ) - k ∧
      exp (η * n / log n) / 2 ≤ goodProfileMean n b a m ∧
      goodPairMoment n b a m (fun P Q => (((P ∩ Q).biUnion id).card : ℝ) * (log n)^3 ≤ n) /
        (goodProfileMean n b a m)^2 ≤ exp ((m.count t : ℝ)^2 / setMean n t + 1030 * (log n)^2) ∧
      goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ ⌊δ * n⌋₊) /
        (goodProfileMean n b a m)^2 ≤ exp (-(η * n / log n / 2)) ∧
      ((2 : ℝ) ^ m.card * profileMean n m) / 2 ≤ goodProfileMean n b a m ∧
      ∃ j ≤ 2, a - j = t ∧ hasRoundedLaw n a j k m := by
  obtain ⟨β₀,η₀,C₀,hβ₀,hη₀,hC₀,h₀⟩ := data_at_crossing (by decide : 0 ≤ 1)
  obtain ⟨β₁,η₁,C₁,hβ₁,hη₁,hC₁,h₁⟩ := data_at_crossing (by decide : 1 ≤ 1)
  let β := min β₀ β₁
  let η := min η₀ η₁
  let C := max C₀ C₁
  have hη : 0 < η := lt_min hη₀ hη₁
  have hC : 0 < C := hC₀.trans_le (le_max_left ..)
  obtain ⟨δ,hδ,hδ',hnear⟩ := uniform_near_complete_pair_moment hC hη
  refine ⟨β,η,δ,lt_min hβ₀ hβ₁,hη,hδ,hδ',?_⟩
  filter_upwards [hnear, uniform_scrambled_pair_moment, h₀, h₁] with n hN hS p₀ p₁
  intro a b t
  obtain ⟨j, β', η', C', p, hcap, hβ', hη', hC'⟩ : ∃ (j : ℕ) (β' η' C' : ℝ),
      crossingData n j β' η' C' ∧ phaseCap n = a-j ∧ β ≤ β' ∧ η ≤ η' ∧ C' ≤ C := by
    by_cases hh : (n : ℝ) ^ (21/20 : ℝ) ≤ setMean n (a-1)
    · refine ⟨0, β₀, η₀, C₀, p₀, ?_, min_le_left .., min_le_left .., le_max_left ..⟩
      exact (ite_eq_left hh : phaseCap n = a).trans (Nat.sub_zero a).symm
    · exact ⟨1, β₁, η₁, C₁, p₁, ite_eq_right hh, min_le_right .., min_le_right .., le_max_right ..⟩
  obtain ⟨k,m,hk,hkn,hcard,hbud,hsize,hshift,hgain,hhalf,hj,hround⟩ := p
  have hsame : aN n - (j+1) = t := by dsimp only [t]; rw [hcap, Nat.sub_sub]
  rw [hsame] at hsize
  have hb : hasDeficitBudget n m C := ⟨hbud.1, hbud.2.1, hbud.2.2.trans
    (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _))⟩
  have hZ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg n))
    (log_natCast_nonneg n)
  have hu := (exp_le_exp.mpr hZ).trans hgain
  have hbt : β * n / (log n)^3 ≤ β' * n / (log n)^3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ' (Nat.cast_nonneg n))
      (pow_nonneg (log_natCast_nonneg n) _)
  have hbound (u) (h : u ∈ m) : b ≤ u ∧ u ≤ t := (hsize u h).2
  have hta : t ≤ a := by dsimp only [t]; rw [hcap]; omega
  have hgap : β * n / (log n)^3 ≤ (threshold n (phaseCap n) : ℝ) - k := by
    rw [hcap]; exact hbt.trans hshift
  exact ⟨k,m,hk,hkn,hcard,hbud.1,hsize,hgap,
    (div_le_div_of_nonneg_right hu (by norm_num)).trans hhalf,
    hS m hbud.1 (hcard ▸ hkn) (fun hz => (hbud.2.1 0 hz).1.false) hbound hhalf,
    hN m hb (hcard ▸ hkn) (fun u h => ⟨(hbound u h).1, (hbound u h).2.trans hta⟩) hu hhalf,
    hhalf, j+1, by omega, hsame, hround⟩

private noncomputable abbrev midRegion (n : ℕ) (m l : Multiset ℕ) := commonProfileRegion (n := n) l
  (fun A B => blockOverlapHistogram A B ∈ middleHistograms n (m-l))

private theorem middle_cover : ∀ᶠ n : ℕ in atTop, ∀ m : Multiset ℕ, m.sum = n →
    (∀ u ∈ m, bN n ≤ u ∧ u ≤ phaseCap n - 1) → ∀ J : Finset (Multiset ℕ),
    goodPairMoment n (bN n) (aN n) m (fun P Q => sizeProfile (P ∩ Q) ∈ J) ≤
      ∑ l ∈ J, goodPairMoment n (bN n) (aN n) m (midRegion n m l) := by
  filter_upwards [middle_good_admissible] with n hgood
  intro m hm hs J; apply cover
  intro G P Q hv
  let L := P.val.val ∩ Q.val.val
  let l := sizeProfile L
  let r := m-l
  have hLP : L ⊆ P.val.val := inter_subset_left
  have hLQ : L ⊆ Q.val.val := inter_subset_right
  refine ⟨l, hv, rfl, ?_⟩
  have hsize (U : W (bN n) (aN n) m G) (S : Finset (Fin n)) (hS : S ∈ U.val.val) :
      bN n ≤ S.card ∧ S.card ≤ phaseCap n - 1 ∧ (G.IsIndepSet S ∨ G.IsClique S) := by
    have hv' := U.val.property.1 ▸ Multiset.mem_map_of_mem card hS
    exact ⟨(hs _ hv').1, (hs _ hv').2, U.property.1 S hS⟩
  have hs' (U : F n m) (hU : L ⊆ U.val) (S : Finset (Fin n)) (hS : S ∈ U.val \ L) :
      S.card ∈ r := by
    change S.card ∈ m - sizeProfile L
    rw [← residual_sizes U hU]; exact Multiset.mem_map_of_mem card hS
  exact hgood P.val.val Q.val.val (P.val.val \ L) (Q.val.val \ L) G r
    P.val.property.2.2 (cover_volume hm P.val) Q.val.property.2.2 (cover_volume hm Q.val)
    (hsize P) (hsize Q) P.property.2 Q.property.2 sdiff_subset sdiff_subset
    (fun S hS hQ => (mem_sdiff.mp hS).2 (mem_inter.mpr ⟨(mem_sdiff.mp hS).1, hQ⟩))
    (hs' P.val hLP) (hs' Q.val hLQ)

/-- **Weighted middle sum from partial-profile means.** Fix $0<\delta\le1$. For all sufficiently
large $n$, take a complete positive profile $m$ of at most $n$ classes in the retained phase
window, whose good mean is at least half the unrestricted oriented mean. Let $J$ be a collection
of subprofiles $l\le m$ leaving at least $\delta n$ residual vertices, such that every $l\in J$
has $M(n,l)\ge B(l,m-l)^2 e^z$. The joint good-pair contribution with common profile in $J$,
normalized by the square of the good mean, is at most $e^{\log4+18(\log n)^2+\sqrt n-z}$.
This includes the cost of summing both common profiles and residual overlap histograms.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here are for pairs of good homogeneous witnesses in the independent-edge law. -/
public theorem middle_region_from_surplus {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∀ (m : Multiset ℕ) (J : Finset (Multiset ℕ)) (z : ℝ), m.sum = n → m.card ≤ n → 0 ∉ m →
      (∀ u ∈ m, b ≤ u ∧ u ≤ t) → ((2 : ℝ)^m.card * profileMean n m) / 2 ≤ goodProfileMean n b a m →
      (∀ l ∈ J, l ≤ m ∧ δ * n ≤ ((m-l).sum : ℝ) ∧
        exp z * (profileMarkings l (m-l) : ℝ)^2 ≤ profileMean n l) →
      goodPairMoment n b a m (fun P Q => (P ∩ Q).val.map Finset.card ∈ J) /
        (goodProfileMean n b a m)^2 ≤ exp (log 4 + 18 * (log n)^2 + n^(1/2 : ℝ) - z) := by
  filter_upwards [middle_cover, middle_residual_weight hδ hδ', cutoff_geometry] with n hcover hw hg
  intro a b t m J z hm hcard h0 hs hhalf hJ
  let T := exp ((n : ℝ)^(1/2 : ℝ))
  let Z := goodProfileMean n b a m
  let E (l : Multiset ℕ) := goodPairMoment n b a m (midRegion n m l)
  have one (l) (hl : l ∈ J) : E l / Z^2 ≤ 4 * T * exp (-z) := by
    obtain ⟨hle, hsize, hsur⟩ := hJ l hl
    let r := m-l
    have he : l + r = m := add_tsub_cancel_of_le hle
    have hr : r ≤ m := tsub_le_self
    have hfit := (Multiset.sum_add l r).symm.trans ((congrArg Multiset.sum he).trans hm)
    let R (A B : Blks n) := blockOverlapHistogram A B ∈ middleHistograms n r
    have bound (L : F n l) : residualPairWeight (univ \ L.val.biUnion id) r R ≤ T := by
      have hc := (card_biUnion L.property.2.2).trans (congrArg Multiset.sum L.property.1)
      have hf : r.sum = (univ \ L.val.biUnion id).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc]; omega
      apply hw _ r hf (hf ▸ hsize) ((Multiset.card_le_card hr).trans hcard)
        (fun u hu => (hs u (Multiset.mem_of_le hr hu)).2)
    have hp := good_common_profile_bound b a l r R (fun h => h0 (Multiset.mem_of_le hle h))
      (fun h => h0 (Multiset.mem_of_le hr h)) hfit.le (exp_pos _).le bound
    rw [he] at hp
    apply (hp.2 hhalf).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let B := (profileMarkings l r : ℝ)
    have hB : 0 < B := Nat.cast_pos.mpr (prod_pos fun u _ => Nat.choose_pos (by
      rw [Multiset.count_add]; omega))
    have hM : 0 < profileMean n l := (mul_pos (exp_pos z) (sq_pos_of_pos hB)).trans_le hsur
    apply (div_le_iff₀ (mul_pos (by positivity) hM)).mpr
    rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos z)]
    rw [mul_comm (B ^ 2) (exp z)]; exact hsur.trans
      (le_mul_of_one_le_left hM.le (one_le_pow₀ (by norm_num)))
  have Jsub : J ⊆ m.powerset.toFinset := fun l hl =>
    Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (hJ l hl).1)
  have ht : t ≤ a := by dsimp only [t,phaseCap,a]; split_ifs <;> omega
  have hcnt := (card_le_card Jsub).trans
    (profile_card_bound n a m hcard (fun u hu => (hs u hu).2.trans ht))
  have hcnt' : (J.card : ℝ) ≤ exp (18 * (log n)^2) :=
    (show (J.card : ℝ) ≤ ((n+1 : ℕ):ℝ)^(a+1) by exact_mod_cast hcnt).trans hg.2.2.1
  apply (div_le_div_of_nonneg_right (hcover m hm hs J) (sq_nonneg Z)).trans
  rw [sum_div]; apply (sum_le_sum one).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hcnt' (by dsimp [T]; positivity)).trans_eq
  dsimp only [T]
  rw [← exp_log (by norm_num : (0 : ℝ) < 4), ← exp_add, ← exp_add, ← exp_add, log_exp]
  congr 1; ring

private theorem middle_errors {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    log 4 + 18 * (log n)^2 + (n : ℝ)^(1/2 : ℝ) ≤ ε * n / (log n)^3 := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have lim := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp ht
  have h5 := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp ht
  filter_upwards [lim.eventually_lt_const (by positivity : 0 < ε/2),
    h5.eventually_lt_const (by positivity : 0 < ε/42), cutoff_geometry, eventually_ge_atTop 1]
    with n hf h5 hg hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hX : 1 ≤ log (n : ℝ) := hg.1
  have hx := zero_lt_one.trans_le hX
  change (log n) ^ (5 : ℝ) / (n : ℝ) ^ (1 : ℝ) < _ at h5
  rw [show (log n) ^ (5 : ℝ) = (log n)^5 from rpow_natCast .., rpow_one, div_lt_iff₀ hn0] at h5
  change (log n) ^ (3 : ℝ) / (n : ℝ) ^ (1/2 : ℝ) < _ at hf
  rw [show (log n) ^ (3 : ℝ) = (log n)^3 from rpow_natCast ..] at hf
  have hpow := (div_lt_iff₀ (rpow_pos_of_pos hn0 (1/2 : ℝ))).mp hf
  have he : (n : ℝ)^(1/2 : ℝ) * n^(1/2 : ℝ) = n := by rw [← rpow_add hn0]; norm_num
  apply (le_div_iff₀ (pow_pos hx 3)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
    (pow_nonneg hx.le 3), mul_lt_mul_of_pos_right hpow (rpow_pos_of_pos hn0 (1/2 : ℝ)),
    congrArg (ε/2 * ·) he, h5, pow_le_pow_right₀ hX (by decide : 3 ≤ 5)]

/-- **Small-middle good-pair contribution.** For large $n$, let $m$ be a complete positive
profile of at most $n$ classes in the retained phase window with good mean at least half the
unrestricted oriented mean. For good pairs with common size profile $l$, restrict to $l\le m$
and common volume $v$ between $n/(\log n)^3$ and $n/10000$, inclusive. Their aggregate
contribution normalized by the square of the good mean is at most $\exp(-n/(2000(\log n)^3))$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here are for pairs of good homogeneous witnesses in the independent-edge law. -/
public theorem small_middle_pair_moment : ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    let b := a - retainedWidth n
    let t := phaseCap n - 1
    ∀ m : Multiset ℕ, m.sum = n → m.card ≤ n → 0 ∉ m → (∀ u ∈ m, b ≤ u ∧ u ≤ t) →
      ((2 : ℝ)^m.card * profileMean n m)/2 ≤ goodProfileMean n b a m →
      let J := m.powerset.toFinset.filter (fun l => n ≤ (l.sum : ℝ)*(log n)^3 ∧ 10000*l.sum ≤ n)
      goodPairMoment n b a m (fun P Q => (P ∩ Q).val.map Finset.card ∈ J) /
        (goodProfileMean n b a m)^2 ≤ exp (-(n / (2000 * (log n)^3))) := by
  filter_upwards [middle_region_from_surplus (by norm_num : (0 : ℝ) < 1/2) (by norm_num),
    small_middle_partial_profile, middle_errors (by norm_num : (0 : ℝ) < 1/2000), cutoff_geometry]
    with n hreg hpart herr hg
  intro a b t m hm hcard h0 hs hh J
  have hX : 0 < log (n : ℝ) := zero_lt_one.trans_le hg.1
  let z := n / (1000 * (log n)^3)
  apply (hreg m J z hm hcard h0 hs hh ?_).trans
  · apply exp_le_exp.mpr
    apply (sub_le_sub_right herr z).trans_eq
    dsimp only [z]; field_simp; ring
  · intro l hl
    obtain ⟨hmem, hlo, hhi⟩ := mem_filter.mp hl
    have hle := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hmem)
    let r := m-l
    have he : l+r=m := add_tsub_cancel_of_le hle
    have hv : l.sum+r.sum=n :=
      (Multiset.sum_add ..).symm.trans ((congrArg Multiset.sum he).trans hm)
    refine ⟨hle, ?_, ?_⟩
    · have hnat : n ≤ 2 * r.sum := by omega
      change (1/2 : ℝ)*n ≤ (r.sum : ℝ)
      linarith only [show (n : ℝ) ≤ 2 * r.sum by exact_mod_cast hnat]
    · have hsur := hpart l r (by rw [he,hm]) (by rw [he]; exact hcard)
        (fun h => h0 (Multiset.mem_of_le hle h)) (by rw [he]; exact hs) hlo hhi
      have hlower : z ≤ (l.sum : ℝ) / 1000 := by
        apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos hX 3))).mpr
        linarith only [hlo]
      exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hlower) (sq_nonneg _)).trans hsur

/-- **Four vertex-volume ranges cover the good second moment.** For a complete profile $m$ on
$n$ vertices, fix natural test cutoffs $b,a$ and real $\delta$. Let $Z$ count unordered
homogeneous block families of profile $m$ passing the three tests in one uniform graph. For an
ordered pair of such families, let $v$ be the number of vertices in identical blocks and
$s=n-v$. The second moment $\mathbb E Z^2$ is at most the sum of contributions from:

* $v(\log n)^3\le n$;
* $n\le v(\log n)^3$ and $10000v\le n$;
* $10000v\ge n$ and $s\ge\delta n$;
* $s\le\max(0,\lfloor\delta n\rfloor)$.

The middle tests use the common size multiset. The ranges can overlap at endpoints; the bound
is a cover, not a disjoint decomposition. At $n=0,1$ use $\log 0=0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024] for the three-range ordinary-coloring
split. The four-region cover for homogeneous blocks, including its endpoints, is derived here. -/
public theorem four_region_cover {n : ℕ} (b a : ℕ) (δ : ℝ) (m : Multiset ℕ) (hm : m.sum = n) :
    let J := m.powerset.toFinset.filter (fun l => n ≤ (l.sum : ℝ) * (log n)^3 ∧ 10000*l.sum ≤ n)
    let L := m.powerset.toFinset.filter (fun l => n ≤ 10000*l.sum ∧ δ*n ≤ ((m-l).sum : ℝ))
    goodProfileSecond n b a m ≤
      goodPairMoment n b a m (fun P Q => (((P ∩ Q).biUnion id).card : ℝ) * (log n)^3 ≤ n) +
      goodPairMoment n b a m (fun P Q => (P ∩ Q).val.map Finset.card ∈ J) +
      goodPairMoment n b a m (fun P Q => (P ∩ Q).val.map Finset.card ∈ L) +
      goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ ⌊δ*n⌋₊) := by
  intro J L
  let R : Fin 4 → Blks n → Blks n → Prop := ![
    fun P Q => (((P ∩ Q).biUnion id).card : ℝ) * (log n)^3 ≤ n,
    fun P Q => sizeProfile (P ∩ Q) ∈ J, fun P Q => sizeProfile (P ∩ Q) ∈ L,
    fun P Q => outsideCommon P Q ≤ ⌊δ*n⌋₊]
  have h := cover (m := m) (b := b) (a := a) (univ : Finset (Fin 4)) (fun _ _ => True) R
  rw [goodPairMoment_all, Fin.sum_univ_four] at h
  apply h
  intro G P Q _
  let S := P.val.val ∩ Q.val.val
  let l := sizeProfile S
  have hU : (S.biUnion id).card = l.sum :=
    card_biUnion (P.val.property.2.2.subset inter_subset_left)
  obtain ⟨hle,hres,_⟩ := common_size hm P.val Q.val
  have hmem := Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hle)
  by_cases h₀ : (l.sum : ℝ)*(log n)^3 ≤ n
  · refine ⟨0,mem_univ _,?_⟩
    change ((S.biUnion id).card : ℝ)*(log n)^3 ≤ n
    rw [hU]; exact h₀
  by_cases h₁ : 10000 * l.sum ≤ n
  · exact ⟨1,mem_univ _,mem_filter.mpr ⟨hmem,(le_of_not_ge h₀),h₁⟩⟩
  by_cases h₃ : outsideCommon P.val.val Q.val.val ≤ ⌊δ*n⌋₊
  · exact ⟨3,mem_univ _,h₃⟩
  exact ⟨2,mem_univ _,mem_filter.mpr ⟨hmem,le_of_not_ge h₁,hres ▸
    (Nat.lt_of_floor_lt (lt_of_not_ge h₃)).le⟩⟩

end SimpleGraph.BoundedColoring
