/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import MathlibExt.GroupTheory.MinimumConditionCountable.Dynamics

/-!
# Periodic strips for primitive translations

Periodic paths, overlap bounds and axes of rigid motions of infinite order.
-/

/-! ## Coincidences of translates of a periodic sequence -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {p : I}
  {a b h : G} {r C n m i : ℕ}

private theorem reverse_disp (hi : X.Isometric G) (a : G) (p : I) (n : ℕ) :
    X.disp a⁻¹ p n = X.disp a p n := by
  rw [disp, inv_pow, ← hi (a ^ n), smul_inv_smul, X.symm, disp]

private theorem follow_parallel (hi : X.Isometric G) (ht : X.Travels a p C)
    (hb : ∀ k, X.disp b p k = X.disp a p k)
    (h0 : X.D p (h • p) ≤ r) (h1 : X.D (a ^ n • p) (h • b ^ m • p) ≤ r)
    (hin : i ≤ n) (him : i ≤ m) :
    X.D (a ^ i • p) (h • b ^ i • p) ≤ 3*r + C + X.δ := by
  have h2 := X.tri (h • p) p (h • b ^ m • p)
  have h3 := X.tri p (a ^ n • p) (h • b ^ m • p)
  have h4 := X.tri (h • b ^ i • p) (h • p) p
  have h5 := X.tri (h • b ^ i • p) (h • b ^ m • p) (a ^ n • p)
  have h6 := X.quad (a ^ i • p) (h • b ^ i • p) p (a ^ n • p)
  rw [hi, X.symm (h • p) p] at h2
  rw [hi, X.symm (b ^ i • p) p, X.symm (h • p) p] at h4
  rw [hi, gap hi _ _ him, hb, X.symm (h • b ^ m • p) (a ^ n • p)] at h5
  rw [X.symm (a ^ i • p) p, gap hi _ _ hin] at h6
  have ha := ht.excess i (n-i)
  have hz := ht.excess i (m-i)
  rw [Nat.add_sub_of_le hin] at ha
  rw [Nat.add_sub_of_le him] at hz
  have hb' := hb m
  have hb'' := hb i
  unfold disp at *
  omega

/- Relative shift between two parametrizations at index `i`. -/
private def shift (a b h : G) (i : ℕ) := (a ^ i)⁻¹ * h * b ^ i

private theorem shift_eq {j : ℕ} (hij : i ≤ j) (he : shift a b h i = shift a b h j) :
    h * b ^ (j - i) = a ^ (j - i) * h := by
  unfold shift at he
  have ha : a ^ j = a ^ i * a ^ (j-i) := by rw [← pow_add, Nat.add_sub_of_le hij]
  have hb : b ^ j = b ^ (j-i) * b ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
  rw [ha, hb, mul_inv_rev] at he
  have hc := congrArg (fun z => a ^ i * (a ^ (j-i) * z) * (b ^ i)⁻¹) he
  rw [show a ^ i * (a ^ (j-i) * ((a ^ i)⁻¹ * h * b ^ i)) * (b ^ i)⁻¹ = a ^ (j-i) * h by
    rw [← mul_assoc (a ^ i), ((Commute.refl a).pow_left i |>.pow_right (j-i)).eq]; group] at hc
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hc.symm

private theorem Rigid.prevent (hr : Rigid a) (hb : b = a ∨ b = a⁻¹) (hh : h ∉ Subgroup.zpowers a) :
    Function.Injective (shift a b h) := by
  have aux (i j : ℕ) (he : shift a b h i = shift a b h j) : ¬ i < j := by
    intro hij
    have hm := shift_eq hij.le he
    apply hh
    apply hr h (j-i) (by omega)
    rcases hb with rfl | rfl
    · exact Or.inl hm
    · right
      rw [inv_pow] at hm
      calc
        _ = (a ^ (j-i))⁻¹ * (a ^ (j-i) * h) * a ^ (j-i) := by group
        _ = _ := by rw [← hm]; group
  intro i j he
  exact le_antisymm (le_of_not_gt (aux j i he.symm)) (le_of_not_gt (aux i j he))

private theorem shift_pair (hi : X.Isometric G) {i l : ℕ} :
    X.D (a ^ l • p) (shift a b h i • b ^ l • p) =
      X.D (a ^ (i+l) • p) (h • b ^ (i+l) • p) := by
  rw [← hi (a ^ i), ← mul_smul, ← mul_smul, shift, ← mul_assoc (a ^ i) _ (b ^ i),
    mul_inv_cancel_left, ← pow_add, mul_smul h, ← mul_smul (b ^ i), ← pow_add]

private theorem bound_shifts (hi : X.Isometric G) (hac : X.Acyl G) (ht : X.Travels a p C)
    (hr : Rigid a) (r : ℕ) : ∃ L : ℕ, ∀ h : G, h ∉ Subgroup.zpowers a →
    ∀ b : G, (b = a ∨ b = a⁻¹) → ∀ n m : ℕ,
    X.D p (h • p) ≤ r → X.D (a ^ n • p) (h • b ^ m • p) ≤ r → X.disp a p n ≤ L := by
  classical
  let E := 3*r + C + X.δ
  obtain ⟨N,M,hM⟩ := hac (2 * E)
  obtain ⟨l, hl⟩ := ht.unbounded N
  obtain ⟨L, hL⟩ := ((Set.finite_Iic (M + l)).image (X.disp a p)).bddAbove
  refine ⟨L + 2*r, ?_⟩
  intro h hh b hb n m h0 h1
  have he (k : ℕ) : X.disp b p k = X.disp a p k := by
    rcases hb with rfl | rfl
    · rfl
    · exact reverse_disp hi _ _ _
  by_contra! hn
  have hn' : M+l < n := by
    by_contra! hle
    have : X.disp a p n ≤ L := hL ⟨n,hle,rfl⟩
    omega
  have hm' : M+l < m := by
    by_contra! hle
    have he' : X.D (h • p) (h • b ^ m • p) ≤ L :=
      (hi h _ _).le.trans ((he m).le.trans (hL ⟨m,hle,rfl⟩))
    have hu := X.tri p (h • p) (a ^ n • p)
    have hv := X.tri (h • p) (h • b ^ m • p) (a ^ n • p)
    rw [X.symm (h • b ^ m • p) (a ^ n • p)] at hv
    unfold disp at hn
    omega
  have bound (i k : ℕ) (hi' : i ≤ M) (hk : k ≤ l) :
      X.D (a ^ k • p) (shift a b h i • b ^ k • p) ≤ E := by
    rw [shift_pair hi]
    exact follow_parallel hi ht he h0 h1 (by omega) (by omega)
  have hn0 : N ≤ X.D p (b ^ l • p) := hl.le.trans_eq (he l).symm
  obtain ⟨S,hs,hS⟩ := hM _ _ hn0
  let F (i : ℕ) := (shift a b h 0)⁻¹ * shift a b h i
  have hinj : Function.Injective F := fun _ _ he => Rigid.prevent hr hb hh (mul_left_cancel he)
  have aux (i k : ℕ) (hi' : i ≤ M) (hk : k ≤ l) :
      X.D (b ^ k • p) (F i • b ^ k • p) ≤ 2 * E := by
    unfold F
    rw [mul_smul, ← hi (shift a b h 0), smul_inv_smul]
    have h2 := X.tri (shift a b h 0 • b ^ k • p) (a ^ k • p) (shift a b h i • b ^ k • p)
    rw [X.symm _ (a ^ k • p)] at h2
    exact h2.trans ((Nat.add_le_add (bound 0 k (Nat.zero_le _) hk) (bound i k hi' hk)).trans_eq
      (two_mul E).symm)
  have hsub : (Finset.range (M + 1)).image F ⊆ S := by
    intro v hv
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hv
    have him : i ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
    exact hS ⟨by simpa using aux i 0 him (Nat.zero_le _), aux i l him le_rfl⟩
  have hcard := (Finset.card_le_card hsub).trans hs
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Overlap of translates of an entire cyclic orbit -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {p : I} {a : G} {C : ℕ}

/- Diameter of the part of the orbit close to a distinct translate. -/
private def Overlap (X : Net I) (a : G) (p : I) (r L : ℕ) : Prop :=
  ∀ h : G, h ∉ Subgroup.zpowers a → ∀ i j k l : ℤ,
    X.D (a ^ i • p) (h • a ^ k • p) ≤ r → X.D (a ^ j • p) (h • a ^ l • p) ≤ r →
      X.D (a ^ i • p) (a ^ j • p) ≤ L

private theorem orbit_bound (hi : X.Isometric G) (hac : X.Acyl G) (ht : X.Travels a p C)
    (hr : Rigid a) (r : ℕ) : ∃ L, X.Overlap a p r L := by
  obtain ⟨L, hL⟩ := bound_shifts hi hac ht hr r
  refine ⟨L, ?_⟩
  intro h hh i j k l h1 h2
  wlog hij : i ≤ j generalizing i j k l
  · rw [X.symm]
    exact this j i l k h2 h1 (le_of_not_ge hij)
  let u := (a ^ i)⁻¹ * h * a ^ k
  have hu : u ∉ Subgroup.zpowers a := by
    intro he
    have h3 := (Subgroup.zpowers a).mul_mem
      (Subgroup.zpow_mem _ (Subgroup.mem_zpowers a) i) he
    have h4 := (Subgroup.zpowers a).div_mem h3 (Subgroup.zpow_mem _ (Subgroup.mem_zpowers a) k)
    apply hh
    simpa [u, mul_assoc, div_eq_mul_inv] using h4
  have h0 : X.D p (u • p) ≤ r := by
    rw [← hi (a ^ i), ← mul_smul, show a ^ i * u = h * a ^ k by unfold u; group, mul_smul]
    exact h1
  obtain ⟨b, hb, n, he⟩ : ∃ b : G, (b = a ∨ b = a⁻¹) ∧ ∃ n : ℕ, b ^ n = a ^ (l-k) := by
    rcases Int.eq_nat_or_neg (l-k) with ⟨n, hn | hn⟩
    · exact ⟨a, Or.inl rfl, n, by rw [hn, zpow_natCast]⟩
    · exact ⟨a⁻¹, Or.inr rfl, n, by rw [hn, zpow_neg, zpow_natCast, inv_pow]⟩
  rw [gap_int hi a p hij]
  apply hL u hu b hb _ n h0
  rw [he, ← hi (a ^ i), ← mul_smul, ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega),
    add_sub_cancel, ← mul_smul (a ^ i), show a ^ i * u = h * a ^ k by unfold u; group,
    mul_smul h, ← mul_smul (a ^ k), ← zpow_add, add_sub_cancel]
  exact h2

private theorem extend_overlap {T : Strip X a} {r m b : ℕ}
    (hi : X.Isometric G) (ho : X.Overlap a p (r + 2 * b) m)
    (hT : ∀ x ∈ T.S, ∃ i : ℤ, X.D x (a ^ i • p) ≤ b) : T.Bounded r (m + 2*b) := by
  intro g hg x hx y hy u hu v hv h1 h2
  obtain ⟨i, hi'⟩ := hT x hx
  obtain ⟨j, hj⟩ := hT y hy
  obtain ⟨k, hk⟩ := hT u hu
  obtain ⟨l, hl⟩ := hT v hv
  have near {x u : I} {i k : ℤ} (h : X.D x (g • u) ≤ r) (ha : X.D x (a ^ i • p) ≤ b)
      (hb : X.D u (a ^ k • p) ≤ b) : X.D (a ^ i • p) (g • a ^ k • p) ≤ r + 2*b := by
    have h3 := X.tri (a ^ i • p) x (g • a ^ k • p)
    have h4 := X.tri x (g • u) (g • a ^ k • p)
    rw [hi] at h4
    rw [X.symm _ x] at h3
    omega
  have h5 := ho g hg i j k l (near h1 hi' hk) (near h2 hj hl)
  have h6 := X.tri x (a ^ i • p) y
  have h7 := X.tri (a ^ i • p) (a ^ j • p) y
  rw [X.symm (a ^ j • p) y] at h7
  omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Periodic paths with bounded backtracking -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {a : G}

/-- A periodic unit-step path with bounded additive excess and a linear lower distance bound. -/
public structure Periodic (X : Net I) (a : G) where
  /-- The integer sequence of vertices. -/
  v : ℤ → I
  /-- The period in the parameter. -/
  n : ℕ
  /-- The period is positive. -/
  pos : 0 < n
  /-- Advancing one period acts by the generator. -/
  move : ∀ i : ℤ, v (i + n) = a • v i
  /-- Consecutive vertices are at distance at most one. -/
  step : ∀ i : ℤ, X.D (v i) (v (i + 1)) ≤ 1
  /-- The additive excess bound. -/
  c : ℕ
  /-- The distance excess at an intermediate vertex is at most `c`. -/
  excess : ∀ i j k : ℤ, i ≤ j → j ≤ k →
    X.D (v i) (v j) + X.D (v j) (v k) ≤ X.D (v i) (v k) + c
  /-- The coefficient in the lower distance bound. -/
  rate : ℕ
  /-- Parameter differences are bounded by `rate` times one plus the distance. -/
  lower : ∀ i j : ℤ, i ≤ j → (j - i).toNat ≤ rate * (X.D (v i) (v j) + 1)

namespace Periodic

variable (P : Periodic X a)

private theorem translate (i k : ℤ) : P.v (i + k * P.n) = a ^ k • P.v i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, P.move, ih, add_comm (k : ℤ), zpow_add, zpow_one, mul_smul]
  | pred k ih =>
    apply smul_left_cancel a
    rw [← P.move, show i + (-(k : ℤ) - 1) * P.n + P.n = i + -(k : ℤ) * P.n by ring,
      ih, ← mul_smul, show a * a ^ (-(k : ℤ) - 1) = a ^ (-(k : ℤ)) by
        rw [zpow_sub_one]; group]

/-- Distance between ordered path points is at most the difference in their parameters. -/
public theorem upper (i j : ℤ) (h : i ≤ j) : X.D (P.v i) (P.v j) ≤ (j - i).toNat := by
  let n := (j - i).toNat
  have he : j = i + n := by unfold n; omega
  have aux (k : ℕ) : X.D (P.v i) (P.v (i + k)) ≤ k := by
    induction k with
    | zero => simp [X.self]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (X.tri _ (P.v (i + k)) _).trans (Nat.add_le_add ih (P.step _))
  have ht := aux n
  rw [← he] at ht
  exact ht

/-- Metric balls in the range of a periodic path are finite. -/
public theorem proper (x : I) (hx : x ∈ Set.range P.v) (b : ℕ) :
    {y | y ∈ Set.range P.v ∧ X.D x y ≤ b}.Finite := by
  obtain ⟨i,rfl⟩ := hx
  let N := (P.rate * (b + 1) : ℕ)
  apply ((Set.finite_Icc (i - N) (i + N)).image P.v).subset
  rintro _ ⟨⟨j,rfl⟩, hj⟩
  refine ⟨j, Set.mem_Icc.mpr ?_, rfl⟩
  rcases le_total i j with h | h
  · have he : (j-i).toNat ≤ N := (P.lower _ _ h).trans (Nat.mul_le_mul_left _ (by omega))
    omega
  · rw [X.symm] at hj
    have he : (i-j).toNat ≤ N := (P.lower _ _ h).trans (Nat.mul_le_mul_left _ (by omega))
    omega

private theorem block (i : ℤ) : ∃ j : ℤ, 0 ≤ j ∧ j < P.n ∧ ∃ k : ℤ, i = j + k * P.n := by
  have h : 0 < (P.n : ℤ) := by exact_mod_cast P.pos
  exact ⟨i % P.n, Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h, i / P.n,
    by rw [mul_comm, Int.emod_add_mul_ediv]⟩

/-- The strip of a periodic path in an isometric action with free pairs. -/
@[expose] public def strip (hi : X.Isometric G) (hf : System.FreePairs G I) : Strip X a where
  S := Set.range P.v
  ne := Set.range_nonempty _
  iso := hi
  free := hf
  stable := by
    intro g hg x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    obtain ⟨i, rfl⟩ := hx
    exact ⟨_, P.translate i k⟩
  proper := P.proper
  cover := by
    refine ⟨_, (Set.finite_Ico (0 : ℤ) (P.n : ℤ)).image P.v,
      Set.image_subset_range _ _, ?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,hj',k,rfl⟩ := P.block i
    exact ⟨P.v j, ⟨j,⟨hj,hj'⟩,rfl⟩, a ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩,
      (P.translate j k).symm⟩

variable {hi : X.Isometric G} {hf : System.FreePairs G I}

private theorem near_orbit (x : I) (hx : x ∈ Set.range P.v) :
    ∃ k : ℤ, X.D x (a ^ k • P.v 0) ≤ P.n := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,hj,hj',k,rfl⟩ := P.block i
  refine ⟨k, ?_⟩
  rw [← P.translate, X.symm]
  exact (P.upper _ _ (by omega)).trans (by omega)

/-- Nonidentity elements of the period group have unbounded orbits on the path. -/
public theorem runs : (P.strip hi hf).Runs := by
  intro g hg hn x hx N
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hne : k ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨i, rfl⟩ := (show x ∈ Set.range P.v from hx)
  let B := P.rate * (N + 1)
  refine ⟨B + 1, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, ← P.translate]
  let j := i + k * ((B + 1 : ℕ) : ℤ) * P.n
  have h1 : B + 1 ≤ (j - i).natAbs := by
    unfold j
    rw [add_sub_cancel_left, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_natCast]
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hne)).trans
      (Nat.le_mul_of_pos_right _ P.pos)
  by_contra! he
  change X.D (P.v i) (P.v j) ≤ N at he
  have h2 := Nat.mul_le_mul_left P.rate (Nat.succ_le_succ he)
  change _ ≤ B at h2
  rcases le_total i j with h | h
  · have := (P.lower _ _ h).trans h2
    omega
  · rw [X.symm] at h2
    have := (P.lower _ _ h).trans h2
    omega

private theorem bounded {C : ℕ} (hac : X.Acyl G) (hr : Rigid a) (ht : X.Travels a (P.v 0) C) :
    ∀ r, ∃ m, (P.strip hi hf).Bounded r m := by
  intro r
  obtain ⟨m, hm⟩ := Net.orbit_bound hi hac ht hr (r + 2 * P.n)
  exact ⟨_, extend_overlap hi hm P.near_orbit⟩

end Periodic
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## The axis of a periodic path -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Periodic

open Net

variable {I G H : Type} [Group G] [Group H] [MulAction G I] {X : Net I} {a : G}
  (P : Periodic X a) {hi : X.Isometric G} {hf : System.FreePairs G I}

/- A finite portion of a periodic path with either orientation. -/
private theorem portion (i j : ℤ) : ∃ w : ℕ → ℤ, ∃ n, w 0 = i ∧ w n = j ∧
    (∀ u < n, X.D (P.v (w u)) (P.v (w (u+1))) ≤ 1) ∧
    (∀ u ≤ n, X.D (P.v i) (P.v (w u)) + X.D (P.v (w u)) (P.v j) ≤ X.D (P.v i) (P.v j) + P.c) ∧
    ∀ u v : ℕ, u ≤ v → v ≤ n → v - u ≤ P.rate * (X.D (P.v (w u)) (P.v (w v)) + 1) := by
  rcases le_total i j with h | h
  · refine ⟨fun u => i + u, (j - i).toNat, by simp, by dsimp only; omega, ?_, ?_, ?_⟩
    all_goals dsimp only
    · intro u _
      rw [Nat.cast_succ, ← add_assoc]
      exact P.step _
    · intro u hu
      exact P.excess _ _ _ (by omega) (by omega)
    · intro u v huv _
      apply le_trans _ (P.lower _ _ (by omega : i + u ≤ i + (v : ℤ)))
      omega
  · refine ⟨fun u => i - u, (i - j).toNat, by simp, by dsimp only; omega, ?_, ?_, ?_⟩
    all_goals dsimp only
    · intro u _
      rw [X.symm, show i - (u : ℤ) = i - ((u+1 : ℕ) : ℤ) + 1 by omega]
      exact P.step _
    · intro u hu
      rw [X.symm (P.v i) (P.v (i - u)), X.symm _ (P.v j), X.symm (P.v i) (P.v j), add_comm]
      exact P.excess _ _ _ (by omega) (by omega)
    · intro u v huv _
      rw [X.symm]
      apply le_trans _ (P.lower _ _ (by omega : i - (v : ℤ) ≤ i - (u : ℤ)))
      omega

/-- A periodic path gives a strip with a uniform join bound. -/
public theorem joined : ∃ c, (P.strip hi hf).Joined c := by
  let c := P.c + 3 * P.rate + 1
  refine ⟨c, ?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  obtain ⟨w,n,h1,h2,h3,h4,h5⟩ := P.portion i j
  refine ⟨fun k => P.v (w k), n, congrArg P.v h1, congrArg P.v h2, ?_, h3, ?_, ?_⟩
  · intro k _
    rw [Strip.at_origin]
    exact ⟨w k, rfl⟩
  · intro k hk
    exact (h4 k hk).trans (Nat.add_le_add_left (by unfold c; omega) _)
  · intro u v huv hv hd
    apply (h5 u v huv hv).trans
    have hm : 3 * P.rate ≤ c := by unfold c; omega
    calc
      _ ≤ P.rate * (2 * c + 3) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ c * c + 3 * c + 3 := by nlinarith

private theorem cross (i j : ℤ) (d : ℕ) (hd : d ≤ X.D (P.v i) (P.v j)) : ∃ k,
    X.D (P.v i) (P.v k) = d ∧
    X.D (P.v i) (P.v k) + X.D (P.v k) (P.v j) ≤ X.D (P.v i) (P.v j) + P.c := by
  obtain ⟨w,n,h1,h2,h3,h4,-⟩ := P.portion i j
  have aux (m : ℕ) (hm : m ≤ n) (h : d ≤ X.D (P.v i) (P.v (w m))) :
      ∃ k ≤ m, X.D (P.v i) (P.v (w k)) = d := by
    induction m with
    | zero => rw [h1,X.self] at h; exact ⟨0, le_rfl, by rw [h1, X.self]; omega⟩
    | succ m ih =>
      by_cases he : d ≤ X.D (P.v i) (P.v (w m))
      · obtain ⟨k, hk, ht⟩ := ih (by omega) he
        exact ⟨k, by omega, ht⟩
      have hh := (X.tri (P.v i) (P.v (w m)) (P.v (w (m+1)))).trans
        (Nat.add_le_add_left (h3 m hm) _)
      exact ⟨_, le_rfl, by omega⟩
  obtain ⟨k,hk,he⟩ := aux n le_rfl (by rwa [h2])
  exact ⟨_, he, h4 k hk⟩

/-- A periodic path with excess `c` gives a `(c + δ)`-quasiconvex strip. -/
public theorem convex : (P.strip hi hf).Convex (P.c + X.δ) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ z hz
  unfold Net.Between at hz
  obtain ⟨k, he, ht⟩ := P.cross i j (X.D (P.v i) z) (by omega)
  have hq := X.quad z (P.v k) (P.v i) (P.v j)
  rw [X.symm z (P.v i), X.symm (P.v k) (P.v i)] at hq
  exact ⟨P.v k, ⟨k, rfl⟩, by omega⟩

variable {f : H →* G} {t : G} {d : Picture f t}

private noncomputable def axis (P : Periodic d.net a) {C : ℕ} (hr : Rigid a)
    (ht : d.net.Travels a (P.v 0) C) :
    Axis d a where
  T := P.strip d.move d.free
  run := P.runs
  bound := P.bounded d.acyl hr ht
  join := P.joined
  k := P.c + d.net.δ
  convex := P.convex

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Periodic

/-! ## Extending a finite walk periodically -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {p : I} {a : G}

/-- A positive-length walk from `p` to `a • p` with steps of size at most one. -/
public structure Tile (X : Net I) (a : G) (p : I) where
  /-- The length of the walk. -/
  n : ℕ
  /-- The walk has positive length. -/
  pos : 0 < n
  /-- The successive vertices of the walk. -/
  route : ℕ → I
  /-- The initial vertex is `p`. -/
  first : route 0 = p
  /-- At time `n` the walk reaches the translate of `p` by `a`. -/
  last : route n = a • p
  /-- Each step is of length at most one. -/
  edge : ∀ i < n, X.D (route i) (route (i+1)) ≤ 1

namespace Tile

variable (T : Tile X a p)

/-- The integer path obtained by translating a tile by successive powers of `a`. -/
@[expose] public def path (i : ℤ) := a ^ (i / (T.n : ℤ)) • T.route (i % (T.n : ℤ)).toNat

private theorem positive : (0 : ℤ) < T.n := by exact_mod_cast T.pos

private theorem pos_ne : (T.n : ℤ) ≠ 0 := T.positive.ne'

/-- The point at position `i` in block `j` is the translate of the tile point by `aʲ`. -/
public theorem at_index (j : ℤ) {i : ℕ} (hi : i < T.n) :
    T.path (i + j * T.n) = a ^ j • T.route i := by
  have ht : (i : ℤ) < T.n := by exact_mod_cast hi
  rw [path, Int.add_mul_ediv_right _ _ T.pos_ne, Int.add_mul_emod_self_right,
    Int.ediv_eq_zero_of_lt_abs (Int.natCast_nonneg _) (by rw [abs_of_pos T.positive]; exact ht),
    zero_add,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) ht, Int.toNat_natCast]

private theorem index_end (j : ℤ) {i : ℕ} (hi : i ≤ T.n) :
    T.path (i + j * T.n) = a ^ j • T.route i := by
  rcases hi.eq_or_lt with rfl | lt
  · have he : (T.n : ℤ) + j * T.n = ((0 : ℕ) : ℤ) + (j + 1) * T.n := by push_cast; ring
    rw [he, T.at_index _ T.pos, T.first, T.last, zpow_add, zpow_one, mul_smul]
  · exact T.at_index _ lt

private theorem start : T.path 0 = p := by simpa [T.first] using T.at_index 0 T.pos

private theorem locate (i : ℤ) : ∃ k : ℕ, k < T.n ∧ i = (k : ℤ) + (i / T.n) * T.n := by
  have h1 := Int.emod_nonneg i T.pos_ne
  have h2 := Int.emod_lt_of_pos i T.positive
  exact ⟨(i % T.n).toNat, by omega, by rw [Int.toNat_of_nonneg h1, mul_comm, Int.emod_add_mul_ediv]⟩

private theorem periodic (i : ℤ) : T.path (i + T.n) = a • T.path i := by
  obtain ⟨k, hk, he⟩ := T.locate i
  generalize hj : i / (T.n : ℤ) = j at he
  rw [he, show (k : ℤ) + j*T.n + T.n = k + (j+1)*T.n by ring,
    T.at_index _ hk, T.at_index _ hk, add_comm j, zpow_add, zpow_one, mul_smul]

private theorem step (hi : X.Isometric G) (i : ℤ) : X.D (T.path i) (T.path (i+1)) ≤ 1 := by
  obtain ⟨k, hk, he⟩ := T.locate i
  generalize hj : i / (T.n : ℤ) = j at he
  rw [he, show (k : ℤ) + j*T.n + 1 = ((k+1 : ℕ) : ℤ) + j*T.n by push_cast; ring,
    T.at_index _ hk, T.index_end _ (show k+1 ≤ T.n from hk), hi]
  exact T.edge _ hk

private theorem close (hi : X.Isometric G) (i : ℤ) :
    X.D (T.path i) (a ^ (i / T.n) • p) ≤ T.n := by
  obtain ⟨k, hk, he⟩ := T.locate i
  generalize hj : i / (T.n : ℤ) = j at he ⊢
  have h (m : ℕ) (hm : m ≤ T.n) : X.D p (T.route m) ≤ m := by
    induction m with
    | zero => rw [T.first, X.self]
    | succ m ih =>
      exact (X.tri p (T.route m) _).trans (Nat.add_le_add (ih (by omega)) (T.edge _ hm))
  rw [he, T.at_index _ hk, hi, X.symm]
  exact (h k hk.le).trans hk.le

private theorem monotone {i j : ℤ} (h : i ≤ j) (ht : 0 ≤ (T.n : ℤ)) :
    i / (T.n : ℤ) ≤ j / (T.n : ℤ) := by
  obtain ⟨u, hu, hi⟩ := T.locate i
  obtain ⟨v, hv, hj⟩ := T.locate j
  by_contra! he
  have hh := mul_le_mul_of_nonneg_right (show j / (T.n : ℤ) + 1 ≤ i / T.n by omega) ht
  rw [add_mul, one_mul] at hh
  omega

private theorem compare (hi : X.Isometric G) {i j : ℤ} (hij : i ≤ j) :
    let u := (j / T.n - i / T.n).toNat
    X.D (T.path i) (T.path j) ≤ X.disp a p u + 2 * T.n ∧
    X.disp a p u ≤ X.D (T.path i) (T.path j) + 2 * T.n := by
  have hle : i / (T.n : ℤ) ≤ j / (T.n : ℤ) := T.monotone hij (by omega)
  let x := a ^ (i / (T.n : ℤ)) • p
  let y := a ^ (j / (T.n : ℤ)) • p
  have hx : X.D (T.path i) x ≤ T.n := T.close hi i
  have hy : X.D (T.path j) y ≤ T.n := T.close hi j
  have h1 := X.tri (T.path i) x (T.path j)
  have h2 := X.tri x y (T.path j)
  have h3 := X.tri x (T.path i) y
  have h4 := X.tri (T.path i) (T.path j) y
  rw [X.symm y (T.path j)] at h2
  rw [X.symm x (T.path i)] at h3
  dsimp only
  rw [← Net.gap_int hi _ _ hle]
  change X.D (T.path i) (T.path j) ≤ X.D x y + _ ∧ X.D x y ≤ _
  omega

/-- Under isometries, `Travels` gives a periodic tile path of excess `C + 6n`. -/
public theorem travel {C : ℕ} (hi : X.Isometric G) (ht : X.Travels a p C) :
    ∃ P : Periodic X a, P.v = T.path ∧ P.c = C + 6 * T.n := by
  let D := C * (2*T.n+1) + 1
  refine ⟨⟨T.path, T.n, T.pos, T.periodic, T.step hi, C + 6*T.n, ?_, D*T.n, ?_⟩, rfl, rfl⟩
  · intro i j k hij hjk
    have h1 := (T.compare hi hij).1
    have h2 := (T.compare hi hjk).1
    have h3 := (T.compare hi (hij.trans hjk)).2
    have h4 := ht.excess (j / T.n - i / T.n).toNat (k / T.n - j / T.n).toNat
    have he1 := T.monotone hij (Int.natCast_nonneg T.n)
    have he2 := T.monotone hjk (Int.natCast_nonneg T.n)
    rw [show (j / T.n - i / T.n).toNat + (k / T.n - j / T.n).toNat =
      (k / T.n - i / T.n).toNat by omega] at h4
    omega
  · intro i j hij
    let m := (j / T.n - i / T.n).toNat
    let d := X.D (T.path i) (T.path j)
    have h : X.disp a p m ≤ d + 2 * T.n := (T.compare hi hij).2
    have hu : m+1 ≤ D * (d+1) := by
      have h1 : X.disp a p m + 1 ≤ (2*T.n+1) * (d+1) := by nlinarith
      have h2 := (ht.lower m).trans (Nat.mul_le_mul_left C h1)
      unfold D
      nlinarith
    have he := T.monotone hij (Int.natCast_nonneg T.n)
    have ht' : (j-i).toNat ≤ (m+1) * T.n := by
      obtain ⟨u, hu, he1⟩ := T.locate i
      obtain ⟨v, hv, he2⟩ := T.locate j
      have hr : ((m : ℕ) : ℤ) = j / T.n - i / T.n := Int.toNat_of_nonneg (by omega)
      rw [Nat.succ_mul]
      have hs : ((m*T.n : ℕ) : ℤ) = j / T.n * T.n - i / T.n * T.n := by
        rw [Nat.cast_mul, hr, sub_mul]
      omega
    exact ht'.trans ((Nat.mul_le_mul_right T.n hu).trans_eq (by unfold d; ring))

end Tile
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## The power step in geometric stages -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net

variable {G H : Type} [Group G] [Group H] {f : H →* G} {t a : G}

/-- In a picture over a group with the minimum condition on subgroups, each rigid element of
infinite order has an axis. -/
public theorem Picture.axis (d : Picture f t) (hw : WellFoundedLT (Subgroup H))
    (ha : ¬IsOfFinOrder a) (hr : Rigid a) : Nonempty (Axis d a) := by
  obtain ⟨p, C, ht⟩ := d.travels hw ha
  have hn : 0 < d.D p (a • p) := Nat.pos_of_ne_zero (fun he =>
    ha (d.stabilizer_torsion hw _ _ ((d.zero _ _).mp he).symm))
  obtain ⟨v, h0, h1, hstep⟩ := d.walk p (a • p)
  let tile : Tile d.net a p := ⟨_, hn, v, h0, h1, hstep⟩
  obtain ⟨P, hP, -⟩ := tile.travel d.move ht
  exact ⟨P.axis hr (C := C) (by rw [hP, tile.start]; exact ht)⟩

private theorem rootAxes (hw : WellFoundedLT (Subgroup H)) (ho : NoInv H) : RootAxes H := by
  intro s d x hx
  obtain ⟨b, hb, hm, hn⟩ := d.primitive hw hx
  exact ⟨b, hm, d.axis hw hn (d.rigid hw ho hb hm hn)⟩

/-- If `H` has the minimum condition on subgroups and no involutions, it satisfies `Powers H`. -/
public theorem powers_of_minimum (hw : WellFoundedLT (Subgroup H)) (ho : NoInv H) : Powers H :=
  (rootAxes hw ho).axial.powers

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
