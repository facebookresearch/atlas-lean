/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.Algebra.Order.Star.Int
public import MathlibExt.GroupTheory.MinimumConditionCountable.ConeAction

/-!
# Acylindricity and displacement of powers

Point stabilizers, acylindricity and cyclic centralizers in geometric stages.
-/

/-! ## A uniform bound on the number of turns -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System Net

variable {I G H : Type} [Group G] [Group H] {f : H →* G} {t : G}

private theorem Picture.fine_all (d : Picture f t) (y : d.I) : FineAt G d.D y := by
  by_cases h : ∃ g : G, g • d.p = y
  · obtain ⟨g, rfl⟩ := h
    intro x hx n
    have hn : g⁻¹ • x ≠ d.p := fun e => hx (inv_smul_eq_iff.mp e)
    apply ((d.fine _ hn n).image (fun k => g * k * g⁻¹)).subset
    rintro k ⟨he, hd⟩
    refine ⟨g⁻¹ * k * g, ⟨?_, ?_⟩, by group⟩
    · rw [mul_smul, mul_smul, he, inv_smul_smul]
    · have ht := Net.move_detour (X := d.net) d.move g⁻¹ hd
      rw [inv_smul_smul] at ht
      rw [mul_smul, smul_inv_smul, mul_smul]
      exact ht
  have hfin : (MulAction.stabilizer G y : Set G).Finite := by
    by_cases hb : MulAction.stabilizer G y = ⊥
    · rw [hb, Subgroup.coe_bot]; exact Set.finite_singleton _
    obtain ⟨k, hk, hn⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hb
    obtain ⟨⟨n, ho, he⟩, ht⟩ := d.small y h k hk hn
    have hfo : IsOfFinOrder k := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, ho.pos, he⟩
    have : Finite (Subgroup.zpowers k) := hfo.finite_zpowers
    exact (Set.toFinite (Subgroup.zpowers k : Set G)).subset fun u hu => ht u hu
  exact fun _ _ _ => hfin.subset fun _ ht => ht.1

namespace Net

variable {X : Net I} {x y p : I} {n m : ℕ}

private def Branching (X : Net I) (n m : ℕ) := ∀ p a : I, ∃ B : Finset I, B.card ≤ m ∧
  ∀ b, X.Turn p n a b → b ∈ B

private theorem branching [MulAction G I] (hm : X.Isometric G) (he : EdgeFinite G X.D)
    (hf : ∀ p, FineAt G X.D p) (n : ℕ) : ∃ m, X.Branching n m := by
  classical
  obtain ⟨S, hs, hS⟩ := he
  let T (e : I × I) := (turn_finite ⟨S,hs,hS⟩ (hf e.1) n e.2).toFinset
  obtain ⟨m, hmax⟩ := (hs.image (fun e => (T e).card)).bddAbove
  refine ⟨m, ?_⟩
  intro p a
  by_cases h : X.D p a = 1
  case neg => exact ⟨∅, by simp, fun b hb => (h hb.1).elim⟩
  obtain ⟨e, he, g, rfl, rfl⟩ := hS p a h
  refine ⟨(T e).image (fun b => g • b), Finset.card_image_le.trans (hmax ⟨e,he,rfl⟩), ?_⟩
  rintro b ⟨h1,h2,i,hi,hd⟩
  refine Finset.mem_image.mpr ⟨g⁻¹ • b, ?_, smul_inv_smul _ _⟩
  unfold T
  rw [Set.Finite.mem_toFinset]
  refine ⟨(hm g e.1 e.2).symm.trans h1, ?_, i, hi, ?_⟩
  · rwa [← hm g, smul_inv_smul]
  · simpa only [inv_smul_smul] using Net.move_detour hm g⁻¹ hd

/- First steps of paths of bounded length that do not revisit their initial point. -/
private def Exit (X : Net I) (p y : I) (n : ℕ) (a : I) :=
  X.D p a = 1 ∧ ∃ k < n, Detour X.D p a k y

private theorem Exit.turn {a b : I} (ha : X.Exit p y n a) (hb : X.Exit p y n b) :
    X.Turn p (2 * n) a b := by
  obtain ⟨ha, i, hi, hd⟩ := ha
  obtain ⟨hb, j, hj, he⟩ := hb
  exact ⟨ha, hb, i+j, by omega, X.detour_join hd (X.detour_rev he)⟩

private theorem Branching.exits (h : X.Branching (2 * n) m) (p y : I) :
    ∃ B : Finset I, B.card ≤ m ∧ ∀ a, X.Exit p y n a → a ∈ B := by
  by_cases hn : ∃ a, X.Exit p y n a
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨B,hB,hh⟩ := h p a
    exact ⟨B,hB,fun b hb => hh b (ha.turn hb)⟩
  exact ⟨∅,by simp,fun a ha => (hn ⟨a,ha⟩).elim⟩

private def Target (X : Net I) (y : I) (n : ℕ) (a b : I) := a = b ∨ X.Exit a y n b

private theorem Branching.reach (h : X.Branching (2 * n) m) (x y : I) (k : ℕ) :
    ∃ B : Finset I, B.card ≤ (m+1)^k ∧ ∀ z, Steps (X.Target y n) x k z → z ∈ B := by
  classical
  induction k with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    intro z hz
    cases hz
    simp
  | succ k ih =>
    obtain ⟨B, hB, hh⟩ := ih
    choose F hF using fun p => h.exits p y
    let H (u : I) := insert u (F u)
    refine ⟨B.biUnion H, ?_, ?_⟩
    · calc
        _ ≤ ∑ u ∈ B, (H u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ B, (m+1) := Finset.sum_le_sum fun u _ =>
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hF u).1 _)
        _ = B.card * (m+1) := by simp
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hB
    · intro z hz
      cases hz with
      | @step _ u _ h1 h2 =>
        refine Finset.mem_biUnion.mpr ⟨u, hh _ h1, ?_⟩
        rcases h2 with rfl | h2
        · exact Finset.mem_insert_self _ _
        exact Finset.mem_insert_of_mem ((hF u).2 _ h2)

end Net
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Edges between disjoint parts of a short path -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

open Rotations.System

variable {I : Type} (X : Net I)

/- Walk with all its vertices in the specified set. -/
private inductive Within (S : Set I) : I → ℕ → I → Prop
  | nil {x : I} (h : x ∈ S) : Within S x 0 x
  | cons {x y z : I} {n : ℕ} (hx : x ∈ S) (he : X.D x y = 1) (h : Within S y n z) :
      Within S x (n+1) z

variable {X} {x y z p q : I} {n m k : ℕ} {S : Set I}

namespace Within

private theorem ends (h : X.Within S x n y) : x ∈ S ∧ y ∈ S := by
  induction h with
  | nil hx => exact ⟨hx,hx⟩
  | cons hx _ _ ih => exact ⟨hx, ih.2⟩

private theorem trans (h : X.Within S x m y) (h' : X.Within S y n z) : X.Within S x (m+n) z := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | cons hx he _ ih => rw [Nat.succ_add]; exact .cons hx he (ih h')

private theorem detour (h : X.Within S x n y) (hp : p ∉ S) : Detour X.D p x n y := by
  induction h with
  | nil hx => exact .start (fun he => hp (he ▸ hx))
  | cons hx he h ih =>
    rw [Nat.add_comm]
    exact X.detour_join (.step (.start (fun e => hp (e ▸ hx))) (X.detour_end ih).1 he) ih

private theorem avoid_or_return (h : X.Within S y n z) (x : I) :
    Detour X.D x y n z ∨ ∃ i ≤ n, X.Within S x i z := by
  induction h with
  | @nil y hy =>
    by_cases he : y = x
    · subst y; exact Or.inr ⟨0, le_rfl, .nil hy⟩
    · exact Or.inl (.start he)
  | @cons y w z n hy he ht ih =>
    by_cases hn : y = x
    · subst y; exact Or.inr ⟨_, le_rfl, .cons hy he ht⟩
    rcases ih with h | ⟨i, hi, hi'⟩
    · left
      rw [Nat.add_comm]
      exact X.detour_join (.step (.start hn) (X.detour_end h).1 he) h
    · exact Or.inr ⟨i, by omega, hi'⟩

private theorem path (h : ∀ z, X.Between x z y → z ∈ S) : X.Within S x (X.D x y) y := by
  generalize he : X.D x y = n
  induction n generalizing x with
  | zero =>
    rw [← (X.zero x y).mp he] at *
    exact .nil (h _ (by simp [Between, X.self]))
  | succ n ih =>
    obtain ⟨z, hz, hz'⟩ := X.part x y (n := 1) (by omega)
    refine .cons (h _ (by simp [Between, X.self])) hz (ih ?_ (by omega))
    intro a ha
    apply h
    unfold Between at *
    have h1 := X.tri x z a
    have h2 := X.tri x a y
    omega

end Within

private theorem pad {E : I → I → Prop} (h : Steps E x n y) (he : E y y) (hn : n ≤ m) :
    Steps E x m y := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact .step ih he

private theorem prepend_target (h : X.Target z k x y) (h' : Steps (X.Target z k) y n p) :
    Steps (X.Target z k) x (n+1) p := by
  rw [Nat.add_comm]
  exact (Steps.edge h).trans h'

private theorem edge_target (hl : X.Within S x m p) (hr : X.Within Sᶜ q n y)
    (he : X.D p q = 1) (hk : m + 1 + n ≤ k) :
    Steps (X.Target y k) x m p ∧ Steps (X.Target y k) x (m+1) q := by
  suffices Steps (X.Target y k) x m p by
    exact ⟨this, .step this (Or.inr ⟨he, n, by omega, hr.detour (fun hn => hn hl.ends.2)⟩)⟩
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    cases hl with
    | nil _ => exact .start
    | @cons x z p i hx hxz h =>
      rcases h.avoid_or_return x with hd | ⟨j,hj,hj'⟩
      · have hq := hr.detour (p := x) (fun hn => hn hx)
        have he' := X.detour_join (Detour.step hd (X.detour_end hq).1 he) hq
        exact prepend_target (Or.inr ⟨hxz, _, by omega, he'⟩) (ih i (by omega) h (by omega))
      · exact pad (ih j (by omega) hj' (by omega)) (Or.inl rfl) (by omega)

private theorem bridge_left {a : I} (hx : X.D x p ≤ k) (ha : X.D p a = k) :
    X.Within {z | X.D p z ≤ k} x (X.D x p + X.D p a) a := by
  apply Within.trans (y := p)
  · apply Within.path
    intro z hz
    change X.D p z ≤ k
    rw [X.symm]
    unfold Between at hz
    omega
  · apply Within.path
    intro z hz
    change X.D p z ≤ k
    unfold Between at hz
    omega

private theorem bridge_right {a : I} (ha : X.D x a = k + 1)
    (h : X.Between x a p) (hy : X.D p y + k < X.D x p) :
    X.Within {z | X.D x z ≤ k}ᶜ a (X.D a p + X.D p y) y := by
  apply Within.trans (y := p)
  · apply Within.path
    intro z hz
    change ¬ X.D x z ≤ k
    unfold Between at h hz
    have := X.tri x z p
    omega
  · apply Within.path
    intro z hz
    change ¬ X.D x z ≤ k
    unfold Between at hz
    have := X.tri x z p
    rw [X.symm p z] at hz
    omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Acylindricity of a geometric stage -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System Net

variable {G I H : Type} [Group G] [Group H] [MulAction G I] {X : Net I} {x y z : I}
  {r m : ℕ} {g : G}

namespace Net

/-- Elements moving each of two given points by at most `r`. -/
@[expose] public def Movers (G : Type) [Group G] [MulAction G I] (X : Net I) (x y : I) (r : ℕ) :=
  {g : G | X.D x (g • x) ≤ r ∧ X.D y (g • y) ≤ r}

/-- For each `r`, sufficiently distant pairs admit uniformly few simultaneous `r`-movers. -/
@[expose] public def Acyl (G : Type) [Group G] [MulAction G I] (X : Net I) : Prop := ∀ r : ℕ,
  ∃ N M : ℕ, ∀ x y, N ≤ X.D x y → ∃ S : Finset G, S.card ≤ M ∧ X.Movers G x y r ⊆ S

private theorem middle_motion (hi : X.Isometric G) (hz : X.Between x z y)
    (h : g ∈ X.Movers G x y r) :
    X.D z (g • z) ≤ r + X.δ := by
  obtain ⟨h1, h2⟩ := h
  have h3 := X.tri (g • z) (g • x) x
  have h4 := X.tri (g • z) (g • y) y
  rw [hi, X.symm (g • x) x] at h3
  rw [hi, X.symm (g • y) y] at h4
  have ht := X.quad z (g • z) x y
  rw [X.symm z x] at ht h3
  unfold Between at hz
  omega

private theorem middle_edge (hxy : X.D x y = 2 * r + 1) :
    ∃ p q, X.D x p = r ∧ X.D x q = r+1 ∧ X.D q y = r ∧ X.D p q = 1 := by
  obtain ⟨v,hv⟩ := X.road.line x y
  have he : X.road.D x y = 2 * r + 1 := hxy
  exact ⟨_, _, hv.initial (i := r) (by omega), hv.initial (i := r+1) (by omega),
    (hv.final (i := r+1) (by omega)).trans (by omega),
    (hv.dist r (r+1) (by omega) (by omega)).trans (by omega)⟩

private theorem branch_motion (hm : X.Isometric G) (hb : X.Branching (2 * (4 * r + 1)) m)
    (hxy : X.D x y = 2 * r + 1) : ∃ p q : I, p ≠ q ∧ ∃ B : Finset I,
    B.card ≤ (m+1)^(4*r+1) ∧ ∀ g ∈ X.Movers G x y r, g • p ∈ B ∧ g • q ∈ B := by
  obtain ⟨p,q,hp,hq,hy,hpq⟩ := middle_edge hxy
  obtain ⟨B, hB, h⟩ := hb.reach x y (4*r+1)
  refine ⟨p,q,fun he => by rw [he, X.self] at hpq; contradiction, B,hB,?_⟩
  rintro g ⟨h1,h2⟩
  have hl := bridge_left h1 ((hm g x p).trans hp)
  have hs : X.Between (g • x) (g • q) (g • y) := by
    unfold Between
    rw [hm, hm, hm]; omega
  have hr := bridge_right ((hm g x q).trans hq) hs (by rw [X.symm (g • y) y, hm]; omega)
  obtain ⟨ha, hb⟩ := edge_target hl hr ((hm g p q).trans hpq) (k := 4*r+1)
    (by rw [hm, hm, X.symm (g • y) y]; omega)
  exact ⟨h _ (pad ha (Or.inl rfl) (by rw [hm]; omega)),
    h _ (pad hb (Or.inl rfl) (by rw [hm]; omega))⟩

private theorem mover_bound (hm : X.Isometric G) (hp : FreePairs G I)
    (hb : X.Branching (2 * (4 * r + 1)) m) (hxy : X.D x y = 2 * r + 1) :
    ∃ S : Finset G, S.card ≤ ((m+1)^(4*r+1))^2 ∧ X.Movers G x y r ⊆ S := by
  classical
  obtain ⟨p,q,hn,B,hB,h⟩ := branch_motion hm hb hxy
  let F (g : G) := (g • p, g • q)
  have hi : Function.Injective F := by
    intro a b he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    apply inv_mul_eq_one.mp
    apply hp _ p q hn
    · rw [mul_smul, inv_smul_eq_iff]; exact h1.symm
    · rw [mul_smul, inv_smul_eq_iff]; exact h2.symm
  let S := X.Movers G x y r
  have hsub : F '' S ⊆ ((B ×ˢ B : Finset _) : Set (I × I)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact Finset.mem_product.mpr (h g hg)
  have hf := ((B ×ˢ B).finite_toSet.subset hsub).of_finite_image hi.injOn
  refine ⟨hf.toFinset, ?_, fun _ h => hf.mem_toFinset.mpr h⟩
  calc
    _ = (hf.toFinset.image F).card := (Finset.card_image_of_injective _ hi).symm
    _ ≤ (B ×ˢ B).card := Finset.card_le_card (by
      intro t ht
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
      exact hsub ⟨g,hf.mem_toFinset.mp hg,rfl⟩)
    _ ≤ _ := by rw [Finset.card_product, sq]; exact Nat.mul_le_mul hB hB

private theorem acylindrical (hm : X.Isometric G) (hp : FreePairs G I) (he : EdgeFinite G X.D)
    (hf : ∀ p, FineAt G X.D p) : X.Acyl G := by
  intro r
  let R := r + X.δ
  obtain ⟨m, hb⟩ := branching hm he hf (2 * (4 * R + 1))
  refine ⟨2 * R + 1, ((m+1)^(4*R+1))^2, ?_⟩
  intro x y hxy
  obtain ⟨z,hz,hz'⟩ := X.part x y hxy
  have ht : X.Between x z y := by unfold Between; omega
  obtain ⟨S, hS, h⟩ := mover_bound hm hp hb hz
  refine ⟨S, hS, ?_⟩
  intro g hg
  exact h ⟨hg.1.trans (Nat.le_add_right _ _), middle_motion hm ht hg⟩

end Net

/-- The isometric action of a picture is acylindrical. -/
public theorem Picture.acyl {f : H →* G} {t : G} (d : Picture f t) : d.net.Acyl G :=
  Net.acylindrical d.move d.free d.edges d.fine_all

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Centres of bounded subgroups in a hyperbolic net -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net Rotations.System
open scoped ENNReal

variable {I G H : Type} [Group H] [Group G] [MulAction G I] {X : Net I}

private theorem dcc_periodic (h : WellFoundedLT (Subgroup H)) (x : H) : IsOfFinOrder x := by
  let S : Set (Subgroup H) := {M | ∃ n : ℕ, 0 < n ∧ M = Subgroup.zpowers (x ^ n)}
  obtain ⟨_, ⟨n, hn, rfl⟩, hm⟩ := WellFoundedLT.exists_minimal h S
    ⟨_, 1, by decide, rfl⟩
  have sub : Subgroup.zpowers (x ^ n) ≤ Subgroup.zpowers ((x ^ n) ^ (2 : ℕ)) := by
    apply hm
    · exact ⟨n * 2, by omega, by rw [pow_mul]⟩
    · exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (sub (Subgroup.mem_zpowers (x ^ n)))
  have hpow : IsOfFinOrder (x ^ n) := by
    by_contra he
    have heq : ((x ^ n) : H) ^ ((2 : ℤ) * k) = (x ^ n) ^ (1 : ℤ) := by
      rw [zpow_mul, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; exact hk
    have hd := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr heq
    rw [orderOf_eq_zero_iff.mpr he, Nat.cast_zero, zero_dvd_iff] at hd
    omega
  obtain ⟨m, hm, he⟩ := hpow.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n * m, Nat.mul_pos hn hm, by rw [pow_mul, he]⟩

/-- In a picture over a group with the minimum condition on subgroups, every element fixing a
vertex has finite order. -/
public theorem Picture.stabilizer_torsion {f : H →* G} {t : G} (d : Picture f t)
    (hw : WellFoundedLT (Subgroup H)) (g : G) (x : d.I) (hg : g • x = x) : IsOfFinOrder g := by
  by_cases h : ∃ k : G, k • d.p = x
  · obtain ⟨k, rfl⟩ := h
    have he := moves.mpr hg
    rw [d.base] at he
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := he
    obtain ⟨n, hn, ha⟩ := (dcc_periodic hw a).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
      rw [← map_pow, ← map_pow, ha, map_one, map_one]⟩
  by_cases hg1 : g = 1
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, by rw [pow_one, hg1]⟩
  obtain ⟨n, hn, he⟩ := (d.small _ h _ hg hg1).1
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn.pos, he⟩

namespace Net

variable {x y p q : I} {n : ℕ} {A : Subgroup G}

/- Two consecutive large projections force strict progress in the metric. -/
private theorem ordered (hx : x ≠ p) (hp : p ≠ q) (hy : y ≠ q)
    (h : (X.threshold : ℝ≥0∞) < X.angle p x q)
    (h' : (X.threshold : ℝ≥0∞) < X.angle q p y) : X.D p q + 2 ≤ X.D x y := by
  have he := X.between_of_large hp hy (X.small_scale.trans_lt h')
  have h1 := X.pos hp
  have h2 := X.pos hx
  have h3 := X.pos hy.symm
  unfold Between at he
  have hn : y ≠ p := by rintro rfl; rw [X.self] at he; omega
  have h4 := X.angle_bypass hp.symm hn (by rw [X.symm q p]; omega)
  have ht : (X.angleBound : ℝ≥0∞) < X.angle p x y := by
    by_contra! hl
    rw [X.angle_symm p q y] at h4
    exact h.not_ge ((X.angle_tri hn x q).trans
      ((add_le_add hl h4).trans_eq (Nat.cast_add _ _).symm))
  have h5 := X.between_of_large hx hn ht
  unfold Between at h5
  omega

private def Centred (X : Net I) (A : Subgroup G) (x : I) (n : ℕ) : Prop :=
  (∀ g ∈ A, X.D x (g • x) ≤ n) ∧ ∀ y : I, ∃ g ∈ A, n ≤ X.D y (g • y)

private theorem centre (h : ∀ g ∈ A, X.D x (g • x) ≤ n) : ∃ y m, X.Centred A y m := by
  obtain ⟨m, ⟨y, hy⟩, hm⟩ := (wellFounded_lt (α := ℕ)).has_min
    {m | ∃ y : I, ∀ g ∈ A, X.D y (g • y) ≤ m} ⟨n, x, h⟩
  refine ⟨y, m, hy, ?_⟩
  intro z
  by_contra! hz
  have := hz _ A.one_mem
  exact hm (m - 1) ⟨z, fun g hg => by have := hz g hg; omega⟩ (by omega)

private theorem Centred.pair (h : X.Centred A x n) (hm : X.Isometric G) {u v : G}
    (hu : u ∈ A) (hv : v ∈ A) : X.D (u • x) (v • x) ≤ n := by
  rw [← hm u⁻¹, inv_smul_smul, ← mul_smul]
  exact h.1 _ (A.mul_mem (A.inv_mem hu) hv)

private theorem Centred.angle (h : X.Centred A x n) (hm : X.Isometric G) {u v : G}
    (hu : u ∈ A) (hv : v ∈ A) (h1 : u • x ≠ p) (h2 : v • x ≠ p) :
    X.angle p (u • x) (v • x) ≤ ((X.threshold + X.threshold : ℕ) : ℝ≥0∞) := by
  by_contra! he
  have large (q : I) (hq : q ≠ p) :
      ∃ a ∈ A, a • x ≠ p ∧ (X.threshold : ℝ≥0∞) < X.angle p (a • x) q := by
    by_cases hh : (X.threshold : ℝ≥0∞) < X.angle p (u • x) q
    · exact ⟨u,hu,h1,hh⟩
    refine ⟨v,hv,h2,?_⟩
    by_contra! ht
    rw [X.angle_symm p (v • x) q] at ht
    exact he.not_ge ((X.angle_tri hq _ _).trans
      ((add_le_add (le_of_not_gt hh) ht).trans_eq (Nat.cast_add _ _).symm))
  have hpos : 0 < n := by
    by_contra! hn
    have hz := (X.zero _ _).mp (Nat.eq_zero_of_le_zero ((h.pair hm hu hv).trans hn))
    rw [hz] at he
    apply he.not_ge
    exact (X.coarse.diagonal _ _ h2).trans (by rw [Nat.cast_add]; exact le_self_add)
  obtain ⟨g, hg, hdist⟩ := h.2 p
  have hn : g • p ≠ p := by intro hh; rw [hh, X.self] at hdist; omega
  obtain ⟨a, ha, ha1, ha2⟩ := large _ hn
  obtain ⟨b, hb, hb1, hb2⟩ := large (g⁻¹ • p) (fun e => hn (inv_smul_eq_iff.mp e).symm)
  have h3 : g • b • x ≠ g • p := fun e => hb1 (smul_left_cancel g e)
  have ht : (X.threshold : ℝ≥0∞) < X.angle (g • p) p ((g * b) • x) := by
    rw [mul_smul, X.angle_symm, ← angle_move hm g⁻¹, inv_smul_smul, inv_smul_smul]
    exact hb2
  have h4 := ordered ha1 hn.symm (show (g*b) • x ≠ g • p by rwa [mul_smul]) ha2 ht
  have h5 := h.pair hm ha (A.mul_mem hg hb)
  omega

end Net
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Bounded orbits of groups of motions in a fine net -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net Rotations.System
open scoped ENNReal

variable {I G H : Type} [Group G] [Group H] [MulAction G I] {X : Net I} {x y p : I}
  {n : ℕ} {A : Subgroup G}

namespace Net

/- A step following a geodesic towards some point in the orbit of `x`. -/
private def Towards (X : Net I) (A : Subgroup G) (x : I) (p b : I) :=
  ∃ g ∈ A, X.Dir p (g • x) b

private theorem Centred.finite_next (h : X.Centred A x n) (hm : X.Isometric G)
    (he : EdgeFinite G X.D)
    (hf : FineAt G X.D p) : {b | X.Towards A x p b}.Finite := by
  by_cases ha : ∃ u ∈ A, u • x ≠ p
  case neg =>
    apply Set.finite_empty.subset
    rintro b ⟨g,hg,hd⟩
    exact (ha ⟨g,hg,Cone.dir_ne hd⟩).elim
  obtain ⟨u, hu, hn⟩ := ha
  obtain ⟨a, hd⟩ := X.direction hn
  apply (turn_finite he hf (X.threshold + X.threshold) a).subset
  rintro b ⟨g,hg,hb⟩
  have hh := X.angle_le.mp (h.angle hm hu hg hn (Cone.dir_ne hb))
  exact ⟨hd.1, hb.1, hh a b hd hb⟩

private theorem along_orbit {g : G} (hg : g ∈ A) (y : I) :
    Steps (X.Towards A x) y (X.D y (g • x)) (g • x) := by
  generalize he : X.D y (g • x) = m
  induction m generalizing y with
  | zero => rw [(X.zero _ _).mp he]; exact .start
  | succ m ih =>
    have hn : g • x ≠ y := by intro h; rw [h, X.self] at he; contradiction
    obtain ⟨a, ha⟩ := X.direction hn
    have ht := ha.2
    unfold Between at ht
    rw [ha.1] at ht
    rw [Nat.add_comm]
    exact (Steps.edge (E := X.Towards A x) (x := y) (y := a) ⟨g,hg,ha⟩).trans
      (ih a (by omega))

private theorem Centred.finite_orbit (h : X.Centred A x n) (hm : X.Isometric G)
    (he : EdgeFinite G X.D)
    (hf : ∀ p, FineAt G X.D p) : {y | ∃ g ∈ A, g • x = y}.Finite := by
  apply (reach_le_finite (fun p => h.finite_next hm he (hf p)) x n).subset
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_,h.1 _ hg,along_orbit hg x⟩

private theorem bounded_subgroup (hm : X.Isometric G) (hp : FreePairs G I) (he : EdgeFinite G X.D)
    (hf : ∀ p, FineAt G X.D p) (h : ∀ g ∈ A, X.D x (g • x) ≤ n) :
    Finite A ∨ ∃ z : I, ∀ g ∈ A, g • z = z := by
  obtain ⟨a, m, ha⟩ := centre h
  by_cases hfix : ∀ g ∈ A, g • a = a
  · exact Or.inr ⟨a, hfix⟩
  push Not at hfix
  obtain ⟨u, hu, hn⟩ := hfix
  let S := {y | ∃ g ∈ A, g • a = y}
  have hs : S.Finite := ha.finite_orbit hm he hf
  have : Finite S := hs.to_subtype
  let F (g : A) : S × S := (⟨g.val • a, g, g.property, rfl⟩,
    ⟨g.val • u • a, g.val * u, A.mul_mem g.property hu, mul_smul _ _ _⟩)
  left
  apply Finite.of_injective F
  intro k l heq
  have h1 : k.val • a = l.val • a := congrArg (fun t : S × S => t.1.val) heq
  have h2 : k.val • u • a = l.val • u • a := congrArg (fun t : S × S => t.2.val) heq
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply hp _ _ _ hn
  · rw [mul_smul, inv_smul_eq_iff]; exact h2.symm
  · rw [mul_smul, inv_smul_eq_iff]; exact h1.symm

end Net

/-- A subgroup with bounded orbit in a picture is finite or fixes a vertex. -/
public theorem Picture.bounded {f : H →* G} {t : G} (d : Picture f t) {A : Subgroup G} {x : d.I}
    (h : ∀ g ∈ A, d.D x (g • x) ≤ n) : Finite A ∨ ∃ z : d.I, ∀ g ∈ A, g • z = z :=
  Net.bounded_subgroup (X := d.net) d.move d.free d.edges d.fine_all h

private theorem Picture.unbounded {f : H →* G} {t : G} (d : Picture f t)
    (hw : WellFoundedLT (Subgroup H)) {g : G} (hg : ¬ IsOfFinOrder g) (x : d.I) (m : ℕ) :
    ∃ i : ℕ, m < d.D x (g ^ i • x) := by
  by_contra! h
  have hs : ∀ u ∈ Subgroup.zpowers g, d.D x (u • x) ≤ m := by
    intro u hu
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rcases Int.eq_nat_or_neg k with ⟨i, rfl | rfl⟩
    · rw [zpow_natCast]; exact h i
    · rw [zpow_neg, zpow_natCast, ← d.move (g ^ i), smul_inv_smul, d.symm]
      exact h i
  rcases d.bounded hs with hf | ⟨z,hz⟩
  · have hi : Infinite (Subgroup.zpowers g) := Infinite.of_injective
      (fun i : ℤ => (⟨g ^ i, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩ : Subgroup.zpowers g))
      (fun _ _ he => Net.pow_injective hg (congrArg Subtype.val he))
    exact not_finite (Subgroup.zpowers g)
  · exact hg (d.stabilizer_torsion hw _ _ (hz _ (Subgroup.mem_zpowers _)))

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Progress of an unbounded cyclic action -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net

variable {G I H : Type} [Group G] [Group H] [MulAction G I] {X : Net I}
  {x y p z : I} {g : G} {R B : ℕ}

namespace Net

private theorem moved (hm : X.Isometric G) (h1 : X.D x (g • x) ≤ R) (h2 : X.D y (g • y) ≤ R)
    (hp : X.Between x p y) (ha : R + X.δ < X.D x p) (hb : R + X.δ < X.D p y) :
    X.D x (g • p) + X.D (g • p) y ≤ X.D x y + 3 * X.δ := by
  have hx := X.tri x (g • x) (g • p)
  have hy := X.tri (g • p) (g • y) y
  rw [hm] at hx
  rw [hm, X.symm (g • y) y] at hy
  have hl := X.quad x (g • p) (g • x) y
  rw [hm, X.symm p x] at hl
  have hr := X.quad (g • p) y x (g • y)
  rw [hm, X.symm y x, X.symm (g • p) x] at hr
  have hq := X.quad x y (g • x) (g • y)
  rw [hm, X.symm y (g • x)] at hq
  have he := X.symm (g • x) y
  unfold Between at hp
  omega

private theorem height_sum (hm : X.Isometric G) (h1 : X.D x (g • x) ≤ R)
    (hd : X.D p (g • p) ≤ R + X.δ) (ha : R + X.δ < X.D x p) :
    X.D x (g • p) + X.D x (g⁻¹ • p) ≤ 2 * X.D x p + X.δ ∧
    2 * X.D x p ≤ X.D x (g • p) + X.D x (g⁻¹ • p) + X.δ := by
  rw [← hm g x (g⁻¹ • p), smul_inv_smul]
  have h2 := X.quad x (g • p) (g • x) p
  rw [hm, X.symm p x, X.symm (g • p) p] at h2
  have h3 := X.quad x p (g • x) (g • p)
  rw [hm, X.symm p (g • x)] at h3
  omega

private theorem progress_middle (hm : X.Isometric G) (h1 : X.D x (g • x) ≤ R)
    (h2 : X.D y (g • y) ≤ R)
    (hp : X.Between x p y) (ha : R + X.δ < X.D x p) (hb : R + X.δ < X.D p y) :
    2 * X.D p (g • p) ≤ X.D p ((g * g) • p) + 9 * X.δ := by
  have hd := middle_motion (g := g) hm hp ⟨h1,h2⟩
  have hsum := height_sum hm h1 hd ha
  have hnear := moved hm h1 h2 hp ha hb
  have hq := X.quad p (g • p) x y
  rw [X.symm p x, X.symm (g • p) x] at hq
  have h3 := X.tri x (g • p) (g⁻¹ • p)
  have h4 := X.tri x (g⁻¹ • p) (g • p)
  rw [X.symm (g • p) (g⁻¹ • p)] at h3
  rw [mul_smul]
  rw [← hm g (g⁻¹ • p) (g • p), smul_inv_smul] at h3 h4
  unfold Between at hp
  omega

private theorem short_motion (hm : X.Isometric G) (h1 : X.D x (g • x) ≤ R) (h2 : X.D y (g • y) ≤ R)
    (hp : X.Between x p y) (ha : R + X.δ < X.D x p) (hb : R + X.δ < X.D p y)
    (hn : X.D p ((g * g) • p) ≤ X.D p (g • p) + B) : X.D p (g • p) ≤ B + 9 * X.δ := by
  have := progress_middle hm h1 h2 hp ha hb
  omega

/-- The second iterate moves `p` farther than the first by more than `B`. -/
@[expose] public def Gain (X : Net I) (g : G) (p : I) (B : ℕ) : Prop :=
  X.D p (g • p) + B < X.D p ((g * g) • p)

private theorem gain_of_unbounded (hm : X.Isometric G) (hac : X.Acyl G) (hg : ¬IsOfFinOrder g)
    (hu : ∀ r, ∃ i : ℕ, r < X.D x (g ^ i • x)) (B : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∃ p, X.Gain (g ^ k) p B := by
  classical
  obtain ⟨N, M, hb⟩ := hac (B + 9 * X.δ)
  let F := Finset.range (M+1)
  let R := F.sup fun i => X.D x (g ^ i • x)
  let t := R + X.δ + 1
  obtain ⟨j, hj⟩ := hu (t + N + t)
  let y := g ^ j • x
  change t + N + t < X.D x y at hj
  obtain ⟨v, hv⟩ := X.road.line x y
  have hv' (i : ℕ) (h1 : t ≤ i) (h2 : i ≤ t + N) : ∀ k ∈ F,
      ¬ X.Gain (g ^ k) (v i) B → X.D (v i) (g ^ k • v i) ≤ B + 9 * X.δ := by
    intro k hk hn
    have h3 : X.D x (v i) = i := hv.initial (show i ≤ X.D x y by omega)
    have h4 : X.D (v i) y = X.D x y - i := hv.final (show i ≤ X.D x y by omega)
    have h5 : X.D x (g ^ k • x) ≤ R := Finset.le_sup (f := fun i => X.D x (g ^ i • x)) hk
    have h6 : X.D y (g ^ k • y) ≤ R := by
      unfold y
      rw [← mul_smul, (Commute.refl g |>.pow_left k |>.pow_right j).eq, mul_smul, hm]
      exact h5
    exact short_motion hm h5 h6 (by unfold Between; omega) (by unfold t at h1; omega)
      (by unfold t at *; omega) (le_of_not_gt hn)
  by_contra! hneg
  have hh (k : ℕ) (p : I) : ¬ X.Gain (g ^ k) p B := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Gain, X.self]
    exact hneg k hk p
  have hN : N ≤ X.D (v t) (v (t + N)) := by
    have h : X.D (v t) (v (t + N)) = t + N - t :=
      hv.dist t _ (by omega) (show t + N ≤ X.D x y by omega)
    omega
  obtain ⟨S, hs, hl⟩ := hb _ _ hN
  have hinj : Function.Injective (fun i : ℕ => g ^ i) := by
    intro i k he
    have := Net.pow_injective hg (a₁ := (i : ℤ)) (a₂ := (k : ℤ)) (by simpa using he)
    exact_mod_cast this
  have hle : F.image (fun i => g ^ i) ⊆ S := by
    intro h he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact hl ⟨hv' t le_rfl (by omega) k hk (hh k _), hv' _ (by omega) le_rfl k hk (hh k _)⟩
  have hc := (Finset.card_le_card hle).trans hs
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
  omega

end Net

private theorem Picture.gain {f : H →* G} {t : G} (d : Picture f t)
    (hw : WellFoundedLT (Subgroup H))
    (hg : ¬ IsOfFinOrder g) (B : ℕ) : ∃ k : ℕ, 0 < k ∧ ∃ p, d.net.Gain (g ^ k) p B :=
  gain_of_unbounded (X := d.net) (x := d.p) d.move d.acyl hg (d.unbounded hw hg d.p) B

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Quasi-additivity of displacement along powers -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

variable {G I : Type} [Group G] [MulAction G I] {X : Net I} {x p : I} {g : G}

/-- The displacement of `p` by the `n`th power of `g`. -/
@[expose] public def disp (X : Net I) (g : G) (p : I) (n : ℕ) := X.D p (g ^ n • p)

/-- Distance along an isometric orbit equals displacement at the difference of the indices. -/
public theorem gap (hi : X.Isometric G) (g : G) (p : I) {m n : ℕ} (hle : m ≤ n) :
    X.D (g ^ m • p) (g ^ n • p) = X.disp g p (n-m) := by
  have he : g ^ n = g ^ m * g ^ (n-m) := by rw [← pow_add, Nat.add_sub_of_le hle]
  rw [he, mul_smul, hi, disp]

/-- For ordered integer indices, orbit distance is displacement at their nonnegative gap. -/
public theorem gap_int (hi : X.Isometric G) (g : G) (p : I) {m n : ℤ} (hle : m ≤ n) :
    X.D (g ^ m • p) (g ^ n • p) = X.disp g p (n-m).toNat := by
  have he : g ^ n = g ^ m * g ^ (n-m) := by rw [← zpow_add, add_sub_cancel]
  rw [he, mul_smul, hi, disp, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

private theorem subadd (hi : X.Isometric G) (g : G) (p : I) (m n : ℕ) :
    X.disp g p (m+n) ≤ X.disp g p m + X.disp g p n := by
  unfold disp
  rw [pow_add, mul_smul]
  exact (X.tri _ (g ^ m • p) _).trans_eq (by rw [hi])

/-- For an isometry with gain above `2δ`, displacement grows by more than `δ` at each step. -/
public theorem pos_gain (hi : X.Isometric G) (h : X.Gain g p (2 * X.δ)) :
    ∀ n, X.disp g p n + X.δ < X.disp g p (n+1) := by
  have h2 : X.disp g p 1 + 2 * X.δ < X.disp g p 2 := by
    simpa only [Gain, disp, pow_one, sq] using h
  intro n
  induction n with
  | zero =>
    have hh : X.disp g p 2 ≤ X.disp g p 1 + X.disp g p 1 := subadd hi g p 1 1
    change X.disp g p 0 + X.δ < X.disp g p 1
    have he : X.disp g p 0 = 0 := by simp [disp, X.self]
    omega
  | succ n ih =>
    change X.disp g p (n+1) + X.δ < X.disp g p (n+2)
    have ht := X.quad p (g ^ (n+1) • p) (g ^ n • p) (g ^ (n+2) • p)
    rw [gap hi g p (show n ≤ n+2 by omega), gap hi g p (show n+1 ≤ n+2 by omega),
      X.symm (g ^ (n+1) • p) (g ^ n • p), gap hi g p (show n ≤ n+1 by omega),
      Nat.add_sub_cancel_left, show n+2-(n+1) = 1 by omega, Nat.add_sub_cancel_left] at ht
    change X.disp g p (n+1) + X.disp g p 2 ≤ max (X.disp g p n + X.disp g p 1)
      (X.disp g p (n+2) + X.disp g p 1) + X.δ at ht
    omega

private theorem gain_excess (hi : X.Isometric G) (h : X.Gain g p (2 * X.δ)) (m n : ℕ) :
    X.disp g p m + X.disp g p n ≤ X.disp g p (m+n) + X.disp g p 1 := by
  cases m with
  | zero => simp [disp, X.self]
  | succ m =>
    have ht := X.quad p (g ^ (m+1) • p) (g ^ m • p) (g ^ (m+1+n) • p)
    rw [gap hi g p (show m ≤ m+1+n by omega), gap hi g p (show m+1 ≤ m+1+n by omega),
      X.symm (g ^ (m+1) • p) (g ^ m • p), gap hi g p (show m ≤ m+1 by omega),
      show m+1+n-m = n+1 by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at ht
    change X.disp g p (m+1) + X.disp g p (n+1) ≤ max (X.disp g p m + X.disp g p n)
      (X.disp g p (m+1+n) + X.disp g p 1) + X.δ at ht
    have hm := pos_gain hi h m
    have hn := pos_gain hi h n
    omega

/-- The displacements of powers have a linear lower bound and bounded additive excess. -/
public structure Travels (X : Net I) (g : G) (p : I) (C : ℕ) : Prop where
  /-- The index is bounded by `C` times one plus the displacement. -/
  lower : ∀ n, n ≤ C * (X.disp g p n + 1)
  /-- The sum of two displacements exceeds the displacement at their sum by at most `C`. -/
  excess : ∀ m n, X.disp g p m + X.disp g p n ≤ X.disp g p (m+n) + C

private theorem of_gain (hi : X.Isometric G) (h : X.Gain g p (2 * X.δ)) :
    X.Travels g p (X.disp g p 1 + 1) := by
  constructor
  · intro n
    have aux : n ≤ X.disp g p n := by
      induction n with
      | zero => omega
      | succ n ih => have := pos_gain hi h n; omega
    exact (Nat.le_succ_of_le aux).trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact fun m n => (gain_excess hi h m n).trans (by omega)

private theorem sub_right (hi : X.Isometric G) (g : G) (p : I) (m n : ℕ) :
    X.disp g p m ≤ X.disp g p (m+n) + X.disp g p n := by
  have ht := X.tri p (g ^ (m+n) • p) (g ^ m • p)
  rw [X.symm (g ^ (m+n) • p), gap hi _ _ (by omega), Nat.add_sub_cancel_left] at ht
  exact ht

private theorem travels_root (hi : X.Isometric G) {k C : ℕ} (hk : 0 < k)
    (h : X.Travels (g ^ k) p C) : ∃ D, X.Travels g p D := by
  obtain ⟨b, hb⟩ := ((Set.finite_Iic (2*k)).image (X.disp g p)).bddAbove
  have small (i : ℕ) (hi : i ≤ 2*k) : X.disp g p i ≤ b := hb ⟨i,hi,rfl⟩
  have est (m r : ℕ) (hr : r ≤ 2*k) :
      X.disp (g ^ k) p m ≤ X.disp g p (k*m+r) + b ∧
      X.disp g p (k*m+r) ≤ X.disp (g ^ k) p m + b := by
    have he : X.disp (g ^ k) p m = X.disp g p (k*m) := by rw [disp, disp, pow_mul]
    rw [he]
    have h1 := subadd hi g p (k*m) r
    have h2 := sub_right hi g p (k*m) r
    have h3 := small _ hr
    omega
  have euclidean (n : ℕ) : ∃ m r, n = k*m+r ∧ r < k :=
    ⟨n / k, n % k, by rw [Nat.div_add_mod], Nat.mod_lt _ hk⟩
  refine ⟨k * (C * (b+1) + 1) + (C + 3*b), ?_, ?_⟩
  · intro n
    obtain ⟨m,r,rfl,hr⟩ := euclidean n
    have h1 := h.lower m
    have h2 := (est m r (by omega)).1
    let l := X.disp g p (k*m+r)
    have h3 : X.disp (g ^ k) p m + 1 ≤ (b+1)*(l+1) := by unfold l; nlinarith
    calc
      _ ≤ k * (C * ((b+1)*(l+1))) + k :=
        Nat.add_le_add (Nat.mul_le_mul_left k (h1.trans (Nat.mul_le_mul_left _ h3))) hr.le
      _ ≤ k * (C * ((b+1)*(l+1))) + k * (l+1) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = k * (C * (b+1) + 1) * (l+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · intro x y
    obtain ⟨m,r,rfl,hr⟩ := euclidean x
    obtain ⟨n,t,rfl,ht⟩ := euclidean y
    have h1 := (est m r (by omega)).2
    have h2 := (est n t (by omega)).2
    have h3 := (est (m+n) (r+t) (by omega)).1
    have h4 := h.excess m n
    rw [show k*m+r+(k*n+t) = k*(m+n)+(r+t) by ring]
    omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Finitely many centralizer cosets -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {p x y z : I}
  {g h : G} {C R : ℕ}

/-- The linear lower bound on displacements implies unbounded displacement. -/
public theorem Travels.unbounded (h : X.Travels g p C) (n : ℕ) : ∃ k, n < X.disp g p k := by
  refine ⟨C * (n+1) + 1, ?_⟩
  by_contra! he
  exact (Nat.not_succ_le_self _) ((h.lower _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ he)))

private theorem Travels.portion (hi : X.Isometric G) (h : X.Travels g p C) {i n : ℕ} (he : i ≤ n) :
    X.D p (g ^ i • p) + X.D (g ^ i • p) (g ^ n • p) ≤ X.D p (g ^ n • p) + C := by
  rw [gap hi _ _ he]
  simpa only [Nat.add_sub_of_le he, disp] using h.excess i (n-i)

private theorem follows_sequence (hi : X.Isometric G) (h : X.Travels g p C) {n : ℕ}
    (ht : X.D p z + X.D z (g ^ n • p) ≤ X.D p (g ^ n • p) + R) :
    ∃ i ≤ n, X.D z (g ^ i • p) ≤ X.disp g p 1 + C + R + X.δ := by
  by_cases hle : X.D p (g ^ n • p) ≤ X.D p z
  · exact ⟨n, le_rfl, by omega⟩
  let S := {i : ℕ | X.D p z ≤ X.D p (g ^ i • p)}
  obtain ⟨i, h1, hmin⟩ := (wellFounded_lt (α := ℕ)).has_min S ⟨n,le_of_not_ge hle⟩
  have h2 := le_of_not_gt (hmin n (le_of_not_ge hle))
  change X.D p z ≤ X.D p (g ^ i • p) at h1
  have h3 : X.D p (g ^ i • p) ≤ X.D p z + X.disp g p 1 := by
    cases i with
    | zero => simp [X.self]
    | succ i =>
      have he : X.D p (g ^ i • p) < X.D p z := lt_of_not_ge fun h => hmin i h (by omega)
      exact (subadd hi g p i 1).trans (Nat.add_le_add_right he.le _)
  have h4 := h.portion hi h2
  have h5 := X.quad z (g ^ i • p) p (g ^ n • p)
  rw [X.symm z p, X.symm (g ^ i • p) p] at h5
  exact ⟨i, h2, by omega⟩

private theorem parallel_middle (hi : X.Isometric G) (h1 : X.D x (h • x) ≤ R)
    (h2 : X.D y (h • y) ≤ R)
    (h3 : R + C + X.δ < X.D x p) (h4 : R + C + X.δ < X.D p y)
    (ht : X.D x p + X.D p y ≤ X.D x y + C) :
    X.D x (h • p) + X.D (h • p) y ≤ X.D x y + C + 3*X.δ := by
  have hx := X.tri x (h • x) (h • p)
  have hy := X.tri (h • p) (h • y) y
  rw [hi] at hx
  rw [hi, X.symm (h • y) y] at hy
  have hl := X.quad x (h • p) (h • x) y
  rw [hi, X.symm p x] at hl
  have hr := X.quad (h • p) y x (h • y)
  rw [hi, X.symm y x, X.symm (h • p) x] at hr
  have hq := X.quad x y (h • x) (h • y)
  rw [hi, X.symm y (h • x)] at hq
  omega

private theorem Travels.recentre (hi : X.Isometric G) (hT : X.Travels g p C) (he : Commute h g) :
    ∃ u ∈ Subgroup.zpowers g, X.D (h • p) (u • p) ≤ X.disp g p 1 + C + (C + 3*X.δ) + X.δ := by
  let r := X.D p (h • p)
  obtain ⟨n, hn⟩ := hT.unbounded (r + C + X.δ)
  have hm (i : ℕ) : X.D (g ^ i • p) (h • g ^ i • p) ≤ r := by
    rw [← mul_smul, (he.pow_right i).eq, mul_smul, hi]
  have ht := hT.portion hi (show n ≤ n+n by omega)
  have h2 : r + C + X.δ < X.D (g ^ n • p) (g ^ (n+n) • p) := by
    rwa [gap hi _ _ (by omega), Nat.add_sub_cancel_left]
  have hv := parallel_middle hi (x := p) (h := h) le_rfl (hm (n+n)) hn h2 ht
  obtain ⟨i, -, hi'⟩ := follows_sequence hi hT (R := C + 3*X.δ) (n := n+n)
    (z := h • g ^ n • p) (by omega)
  refine ⟨(g ^ n)⁻¹ * g ^ i, Subgroup.mul_mem _
    (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
    (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _), ?_⟩
  rw [← hi (g ^ n), ← mul_smul (g ^ n) h, ← (he.pow_right n).eq, mul_smul h,
    ← mul_smul (g ^ n), mul_inv_cancel_left]
  exact hi'

private theorem centralizer_reps (hi : X.Isometric G) (hac : X.Acyl G) (hT : X.Travels g p C) :
    ∃ S : Finset G, ∀ h : G, Commute h g → ∃ v ∈ S, ∃ u ∈ Subgroup.zpowers g, h = v * u := by
  let R := X.disp g p 1 + C + (C + 3*X.δ) + X.δ
  obtain ⟨N, M, hm⟩ := hac R
  obtain ⟨n, hn⟩ := hT.unbounded N
  obtain ⟨S, -, hS⟩ := hm p (g ^ n • p) hn.le
  refine ⟨S, ?_⟩
  intro h hh
  obtain ⟨u, hu, hne⟩ := hT.recentre hi hh
  have hc : Commute h u := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    exact hh.zpow_right _
  have h1 : X.D p ((h * u⁻¹) • p) ≤ R := by
    rw [← hi u, ← mul_smul, ← mul_assoc, hc.symm.eq, mul_inv_cancel_right, X.symm]
    exact hne
  refine ⟨h * u⁻¹, hS ⟨h1, ?_⟩, u, hu, by group⟩
  have h2 : Commute (h * u⁻¹) g := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    exact hh.mul_left (((Commute.refl g).zpow_left _).inv_left)
  rwa [← mul_smul, (h2.pow_right n).eq, mul_smul, hi]

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## The centralizer of an infinite-order motion is infinite cyclic -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net Subgroup
open scoped IsMulCommutative

variable {G H : Type} [Group G] [Group H] {f : H →* G} {t g : G}

private theorem cyclic_of_central (A : Subgroup G) [IsCyclic A] [A.FiniteIndex]
    (hc : A ≤ center G) (ht : ∀ u : G, IsOfFinOrder u → u = 1) : IsCyclic G := by
  let q := MonoidHom.transfer (MonoidHom.id A)
  apply isCyclic_of_injective q
  have key (u : G) (k : ℕ) (v : G) (h : v⁻¹ * u ^ k * v ∈ A) :
      v⁻¹ * u ^ k * v = u ^ k := by
    have he := (Subgroup.mem_center_iff.mp (hc h)) v
    have e : (v⁻¹ * u ^ k * v) * v = u ^ k * v := by
      rw [← he]
      group
    exact mul_right_cancel e
  have ker (u : G) (hu : q u = 1) : u = 1 := by
    have hpow := MonoidHom.transfer_eq_pow (MonoidHom.id A) u (key u)
    have he : u ^ A.index = 1 := congrArg Subtype.val (hpow.symm.trans hu)
    exact ht u (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Subgroup.index_pos, he⟩)
  intro a b he
  exact div_eq_one.mp (ker _ (by rw [map_div, he, div_self']))

private theorem index_of_reps (A : Subgroup G) (S : Set G) (hs : S.Finite)
    (h : ∀ g : G, ∃ u ∈ S, ∃ v ∈ A, g = u * v) : A.FiniteIndex := by
  have H := hs.image (fun u : G => (u : G ⧸ A))
  have he : (fun u : G => (u : G ⧸ A)) '' S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨u,hu,v,hv,rfl⟩ := h g
    exact ⟨u, hu, (QuotientGroup.mk_mul_of_mem u hv).symm⟩
  rw [he] at H
  have : Finite (G ⧸ A) := Set.finite_univ_iff.mp H
  exact Subgroup.finiteIndex_of_finite_quotient

private theorem central_index {S : Finset G}
    (h : ∀ u : G, Commute u g → ∃ v ∈ S, ∃ w ∈ Subgroup.zpowers g, u = v * w)
    (z : Subgroup.centralizer ({g} : Set G)) (hz : z.val = g) :
    (Subgroup.zpowers z).FiniteIndex := by
  let A := Subgroup.centralizer ({g} : Set G)
  apply index_of_reps _ _ (S.finite_toSet.preimage A.subtype_injective.injOn)
  intro x
  obtain ⟨v, hv, w, hw, he⟩ := h x (Subgroup.mem_centralizer_singleton_iff.mp x.property)
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  refine ⟨x / z ^ i, ?_, z ^ i, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _,
    (div_mul_cancel x _).symm⟩
  change ((x : G) / (z : G) ^ i) ∈ S
  rwa [hz, he, mul_div_cancel_right]

/-- In a picture over a group with the minimum condition on subgroups, each infinite-order motion
`g` satisfies `Travels g p C` for some vertex `p` and constant `C`. -/
public theorem Picture.travels (d : Picture f t) (hw : WellFoundedLT (Subgroup H))
    (hg : ¬IsOfFinOrder g) : ∃ (p : d.I) (C : ℕ), d.net.Travels g p C := by
  obtain ⟨k, hk, p, hp⟩ := d.gain hw hg (2 * d.net.δ)
  exact ⟨p, travels_root (X := d.net) d.move hk (of_gain (X := d.net) d.move hp)⟩

private theorem Picture.central_torsion (d : Picture f t) (hw : WellFoundedLT (Subgroup H))
    (hg : ¬ IsOfFinOrder g) {u : G} (hu : IsOfFinOrder u) (he : Commute u g) : u = 1 := by
  obtain ⟨x,hx⟩ := d.torsion u hu
  have hn : g • x ≠ x := fun h => hg (d.stabilizer_torsion hw _ _ h)
  exact d.free u (g • x) x hn (by rw [← mul_smul, he.eq, mul_smul, hx]) hx

private theorem Picture.cyclic_centralizer (d : Picture f t) (hw : WellFoundedLT (Subgroup H))
    (hg : ¬ IsOfFinOrder g) : IsCyclic (Subgroup.centralizer ({g} : Set G)) := by
  let A := Subgroup.centralizer ({g} : Set G)
  let z : A := ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl g)⟩
  obtain ⟨p, C, ht⟩ := d.travels hw hg
  obtain ⟨S,hS⟩ := centralizer_reps (X := d.net) d.move d.acyl ht
  have : (Subgroup.zpowers z).FiniteIndex := central_index hS z rfl
  apply cyclic_of_central (Subgroup.zpowers z)
  · apply Subgroup.zpowers_le.mpr
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.property).eq
  · intro u hu
    obtain ⟨m, hm, he⟩ := hu.exists_pow_eq_one
    apply Subtype.ext
    exact d.central_torsion hw hg (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨m,hm,congrArg Subtype.val he⟩) (Subgroup.mem_centralizer_singleton_iff.mp u.property)

/-- In a picture over a group with the minimum condition on subgroups, the centralizer of an
infinite-order element is infinite cyclic and contains that element. -/
public theorem Picture.primitive (d : Picture f t) (hw : WellFoundedLT (Subgroup H))
    (hg : ¬IsOfFinOrder g) : ∃ a, Subgroup.zpowers a = Subgroup.centralizer ({g} : Set G) ∧
      g ∈ Subgroup.zpowers a ∧ ¬ IsOfFinOrder a := by
  obtain ⟨a, ha⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp (d.cyclic_centralizer hw hg)
  have hm : g ∈ Subgroup.zpowers a := by
    rw [ha]; exact Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)
  exact ⟨a, ha, hm, fun hf => hg (hf.of_mem_zpowers hm)⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Rigidity of the cyclic centralizer -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net Subgroup

variable {G H : Type} [Group G] [Group H] {f : H →* G} {t g a u : G}

/-- Only elements of `⟨a⟩` conjugate a positive power of `a` to itself or its inverse. -/
@[expose] public def Rigid (a : G) : Prop := ∀ u : G, ∀ n : ℕ, 0 < n →
  (u * a ^ n = a ^ n * u ∨ u * a ^ n = (a ^ n)⁻¹ * u) → u ∈ Subgroup.zpowers a

private theorem infinite_pow (hg : ¬IsOfFinOrder g) {n : ℕ} (hn : 0 < n) :
    ¬IsOfFinOrder (g ^ n) := by
  intro h
  obtain ⟨m, hm, he⟩ := h.exists_pow_eq_one
  exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨n*m, Nat.mul_pos hn hm, by rw [pow_mul, he]⟩)

private theorem Picture.commute_common (d : Picture f t) (hw : WellFoundedLT (Subgroup H))
    (hg : ¬ IsOfFinOrder g) (ha : Commute a g) (hu : Commute u g) : Commute a u := by
  obtain ⟨b, hb, -, -⟩ := d.primitive hw hg
  have h : a ∈ zpowers b := by rw [hb, mem_centralizer_singleton_iff]; exact ha
  have h' : u ∈ zpowers b := by rw [hb, mem_centralizer_singleton_iff]; exact hu
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp h
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp h'
  exact ((Commute.refl b).zpow_left i).zpow_right j

private theorem Picture.orientation (d : Picture f t)
    (hw : WellFoundedLT (Subgroup H)) (ho : NoInv H)
    (hg : ¬ IsOfFinOrder g) (he : u * g = g⁻¹ * u) : Commute u g := by
  have hc : Commute (u ^ 2) g := by
    have he' : u * g⁻¹ = g * u := by
      calc
        _ = g * (g⁻¹ * u) * g⁻¹ := by group
        _ = g * u := by rw [← he]; group
    rw [commute_iff_eq, sq, mul_assoc, he, ← mul_assoc, he', mul_assoc]
  by_cases ht : IsOfFinOrder (u ^ 2)
  · have hu := d.central_torsion hw hg ht hc
    rw [d.odd ho _ hu]
    exact Commute.one_left _
  exact d.commute_common hw ht ((Commute.refl _).pow_right _) hc.symm

/-- In a picture over a group with the minimum condition on subgroups and no involutions, an
infinite-order element `a` is rigid if it generates the centralizer of some `g ∈ ⟨a⟩`. -/
public theorem Picture.rigid (d : Picture f t) (hw : WellFoundedLT (Subgroup H)) (ho : NoInv H)
    (h : zpowers a = centralizer ({g} : Set G)) (hg : g ∈ zpowers a)
    (ha : ¬ IsOfFinOrder a) : Rigid a := by
  intro u n hn he
  have ht := infinite_pow ha hn
  have hu : Commute u (a ^ n) := he.elim (fun e => e) (d.orientation hw ho ht)
  have hca : Commute u a := d.commute_common hw ht hu ((Commute.refl a).pow_right _)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hg
  rw [h, mem_centralizer_singleton_iff, ← hk]
  exact hca.zpow_right _

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
