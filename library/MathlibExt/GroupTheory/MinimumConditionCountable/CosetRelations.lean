/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimumConditionCountable.MarkedLines

/-!
# A relation in a prescribed coset

Periodic products with prescribed coset and mutually distinguishable turns.
-/

/-! ## Choosing one turn outside a finite collection -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

open Rotations.System
open scoped ENNReal

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {p x y d u v : I}

private theorem match_reverse (hi : X.Isometric G) {g : G} (hg : g • d = p)
    (h : X.Match p x y (g • u) (g • v)) : X.Match d u v (g⁻¹ • x) (g⁻¹ • y) := by
  have h' := h.move hi g⁻¹
  rw [← hg,inv_smul_smul,inv_smul_smul,inv_smul_smul] at h'
  rcases h' with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨h1.flip,h2.flip⟩
  · exact Or.inr ⟨h2.flip,h1.flip⟩

private theorem finite_directed (hi : X.Isometric G) (hf : FineAt G X.D p) (hx : x ≠ p)
    (hu : u ≠ d) (n : ℕ) : {g : G | g • d = p ∧ X.Narrow p x (g • u) n}.Finite := by
  by_cases h : {g : G | g • d = p ∧ X.Narrow p x (g • u) n}.Nonempty
  case neg => exact Set.not_nonempty_iff_eq_empty.mp h ▸ Set.finite_empty
  obtain ⟨a,ha,he⟩ := h
  have hn : a • u ≠ p := fun e => hu (smul_left_cancel a (e.trans ha.symm))
  apply ((finite_turns hi hf (a • u) hn ((n+n)*X.angleBound)).image (fun r : G => r * a)).subset
  rintro g ⟨hg,hm⟩
  refine ⟨g*a⁻¹, ⟨?_,?_⟩, inv_mul_cancel_right _ _⟩
  · rw [mul_smul, ← ha, inv_smul_smul, hg, ha]
  · rw [mul_smul, inv_smul_smul]; exact he.flip.trans hm hx

private theorem finite_ordered (hi : X.Isometric G) (hf : FineAt G X.D p) (hx : x ≠ p) (hy : y ≠ p)
    (hu : u ≠ d) (hv : v ≠ d) :
    {r : G | r • p = p ∧ ∃ g : G, g • d = p ∧
      X.Narrow p (r • x) (g • u) 3 ∧ X.Narrow p y (g • v) 3}.Finite := by
  have ha := finite_directed hi hf hy hv 3
  apply (ha.biUnion fun g hg => finite_directed hi hf
    (show g • u ≠ p from fun h => hu (smul_left_cancel g (h.trans hg.1.symm))) hx 3).subset
  rintro r ⟨hr,g,hg,h1,h2⟩
  exact Set.mem_iUnion₂.mpr ⟨g,⟨hg,h2⟩,hr,h1.flip⟩

private theorem finite_match (hi : X.Isometric G) (hf : FineAt G X.D p) (hx : x ≠ p) (hy : y ≠ p)
    (d u v : I) : {r : G | r • p = p ∧ u ≠ d ∧ v ≠ d ∧ ∃ g : G, g • d = p ∧
      X.Match p (r • x) y (g • u) (g • v)}.Finite := by
  by_cases h : u ≠ d ∧ v ≠ d
  case neg => exact Set.finite_empty.subset (fun _ e => (h ⟨e.2.1,e.2.2.1⟩).elim)
  apply ((finite_ordered hi hf hx hy h.1 h.2).union (finite_ordered hi hf hx hy h.2 h.1)).subset
  rintro r ⟨hr,-,-,g,hg,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
  · exact Or.inl ⟨hr,g,hg,h1,h2⟩
  · exact Or.inr ⟨hr,g,hg,h2,h1⟩

/- Choose a rotation so that the turn between the rotated first ray and the second ray
is large and never agrees, in either direction, with any of the prescribed turns. -/
private theorem fresh (hi : X.Isometric G) (hf : FineAt G X.D p) (hx : x ≠ p) (hy : y ≠ p)
    {A : Subgroup G} (ha : {r : G | r ∈ A ∧ r • p = p}.Infinite)
    {S : Set (I × I × I)} (hs : S.Finite) :
    ∃ r ∈ A, r • p = p ∧ ¬ X.Narrow p (r • x) y 12 ∧
    ∀ e ∈ S, e.2.1 ≠ e.1 → e.2.2 ≠ e.1 → ∀ g : G, g • e.1 = p →
      ¬ X.Match p (r • x) y (g • e.2.1) (g • e.2.2) := by
  have h1 := finite_directed hi hf hy hx 12
  have h2 := hs.biUnion fun e _ => finite_match hi hf hx hy e.1 e.2.1 e.2.2
  obtain ⟨r, ⟨hr,hr'⟩, hn⟩ := ha.exists_notMem_finite (h1.union h2)
  refine ⟨r,hr,hr',fun h => hn (Or.inl ⟨hr',h.flip⟩),?_⟩
  intro e he h3 h4 g hg hm
  exact hn (Or.inr (Set.mem_iUnion₂.mpr ⟨e,he,hr',h3,h4,g,hg,hm⟩))

private def cuts (X : Net I) (p q : I) := {e : I × I × I | e.2 = (p,q) ∧ e.1 ≠ p ∧ e.1 ≠ q ∧
  (X.threshold : ℝ≥0∞) < X.angle e.1 p q}

private theorem finite_cuts (X : Net I) (p q : I) : (X.cuts p q).Finite := by
  apply ((X.angle_finite p q).image (fun w => (w,p,q))).subset
  rintro ⟨d, w⟩ ⟨he,h1,h2,h3⟩
  exact ⟨d,⟨h1,h2,h3⟩,Prod.ext rfl he.symm⟩

private theorem cut_of_match (hi : X.Isometric G) {g : G} (h1 : g • u ≠ p) (h2 : g • v ≠ p)
    (hx : ¬ X.Narrow p x y 12) (hm : X.Match p x y (g • u) (g • v)) :
    (g⁻¹ • p,u,v) ∈ X.cuts u v := by
  refine ⟨rfl, fun e => h1 (by rw [← e,smul_inv_smul]),
    fun e => h2 (by rw [← e,smul_inv_smul]), ?_⟩
  change (X.threshold : ℝ≥0∞) < X.angle (g⁻¹ • p) u v
  rw [← angle_move hi g, smul_inv_smul]
  have h := hm.apart h1 h2 hx
  unfold Narrow at h
  rw [two_mul] at h
  exact lt_of_not_ge h

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Labelling finitely many turns -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

open Rotations.System

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {p : I} {A : Subgroup G}
  {x y : ℕ → I} {S : Set (I × I × I)} {N : ℕ}

private def Avoids (X : Net I) (p a b : I) (S : Set (I × I × I)) (G : Type)
    [Group G] [MulAction G I] :=
  ∀ e ∈ S, e.2.1 ≠ e.1 → e.2.2 ≠ e.1 → ∀ g : G, g • e.1 = p →
    ¬X.Match p a b (g • e.2.1) (g • e.2.2)

private structure Palette (X : Net I) (A : Subgroup G) (p : I) (x y : ℕ → I) (S : Set (I × I × I))
    (N : ℕ) (r : ℕ → G) : Prop where
  mem : ∀ i < N, r i ∈ A
  fix : ∀ i < N, r i • p = p
  wide : ∀ i < N, ¬ X.Narrow p (r i • x i) (y i) 12
  avoid : ∀ i < N, X.Avoids p (r i • x i) (y i) S G
  earlier : ∀ i < N, ∀ j < i, ∀ g : G, g • p = p →
    ¬ X.Match p (r i • x i) (y i) (g • r j • x j) (g • y j)

private theorem palette (hi : X.Isometric G) (hf : FineAt G X.D p) (hx : ∀ i, x i ≠ p)
    (hy : ∀ i, y i ≠ p) (ha : {r : G | r ∈ A ∧ r • p = p}.Infinite)
    (hs : S.Finite) (N : ℕ) : ∃ r : ℕ → G, X.Palette A p x y S N r := by
  induction N with
  | zero => exact ⟨fun _ => 1, by constructor <;> intro i h <;> omega⟩
  | succ N ih =>
    obtain ⟨r,hr⟩ := ih
    let t (j : ℕ) := (p,r j • x j,y j)
    have ht := hs.union ((Set.finite_Iio N).image t)
    obtain ⟨v,hv,hfix,hw,he⟩ := fresh hi hf (hx N) (hy N) ha ht
    let R (i : ℕ) := if i = N then v else r i
    have hR : R N = v := ite_eq_left rfl
    have before (i : ℕ) (h : i < N) : R i = r i := ite_eq_right h.ne
    refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
      · rwa [hR]
      · rw [before i hi]; exact hr.mem _ hi
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
      · rwa [hR]
      · rw [before i hi]; exact hr.fix _ hi
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
      · rwa [hR]
      · rw [before i hi]; exact hr.wide _ hi
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
      · rw [hR]; exact fun e h => he e (Or.inl h)
      · rw [before i hi]; exact hr.avoid _ hi
    · intro i hi j hj g hg
      have hj' : j < N := by omega
      rw [before _ hj']
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
      · rw [hR]
        have hn : r j • x j ≠ p := fun e => hx j (smul_left_cancel _ (e.trans (hr.fix j hj').symm))
        exact he (t j) (Or.inr (Set.mem_image_of_mem _ hj')) hn (hy j) g hg
      · rw [before i hi]; exact hr.earlier i hi j hj g hg

private theorem Palette.unique (hi : X.Isometric G) {r : ℕ → G} (h : X.Palette A p x y S N r)
    {i j : ℕ} (hi' : i < N) (hj : j < N) {g : G} (hg : g • p = p)
    (hm : X.Match p (r i • x i) (y i) (g • r j • x j) (g • y j)) : i = j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · have hg' : g⁻¹ • p = p := by rw [inv_smul_eq_iff, hg]
    exact False.elim (h.earlier j hj i hlt g⁻¹ hg' (match_reverse hi hg hm))
  · exact he
  exact False.elim (h.earlier i hi' j hgt g hg hm)

private theorem Palette.avoid_gap (hi : X.Isometric G) {r : ℕ → G} (h : X.Palette A p x y S N r)
    {i : ℕ} (hi' : i < N) {g : G} {u v : I} (hs : X.cuts u v ⊆ S)
    (hu : g • u ≠ p) (hv : g • v ≠ p) : ¬X.Match p (r i • x i) (y i) (g • u) (g • v) := by
  intro hm
  have he := cut_of_match hi hu hv (h.wide i hi') hm
  exact h.avoid i hi' _ (hs he) he.2.1.symm he.2.2.1.symm g (smul_inv_smul _ _) hm

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Walking around a periodic list of group elements -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cycle

variable {G : Type} [Group G] {N : ℕ}

private def tag (N : ℕ) (i : ℤ) := (i % (N : ℤ)).toNat

private theorem lt (hN : 0 < N) (i : ℤ) : tag N i < N := by
  unfold tag
  have := Int.emod_lt_of_pos i (show 0 < (N : ℤ) by omega)
  omega

private theorem of_lt {i : ℕ} (h : i < N) : tag N i = i := by
  rw [tag, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem period (i : ℤ) : tag N (i + N) = tag N i := by simp [tag]

private theorem rep (hN : 0 < N) (i : ℤ) : i = (tag N i : ℤ) + i / N * N := by
  rw [tag, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), mul_comm, Int.emod_add_mul_ediv]

private theorem equal {i j : ℤ} (hN : 0 < N) (he : tag N i = tag N j) : ∃ k : ℤ, i = j + k * N := by
  have hi := rep hN i
  have hj := rep hN j
  rw [he] at hi
  exact ⟨i / N - j / N, by rw [sub_mul]; omega⟩

private theorem prev (hN : 0 < N) (i : ℤ) : tag N ((tag N i : ℤ) - 1) = tag N (i-1) := by
  have h : i-1 = ((tag N i : ℤ)-1) + i / N * N := by have := rep hN i; omega
  rw [h]
  unfold tag
  rw [Int.add_mul_emod_self_right]

variable (w : ℤ → G)

private def forwards : ℕ → G
  | 0 => 1
  | n+1 => forwards n * w n

private def backwards : ℕ → G
  | 0 => 1
  | n+1 => backwards n * (w (-(n : ℤ)-1))⁻¹

private def prod : ℤ → G
  | .ofNat n => forwards w n
  | .negSucc n => backwards w (n+1)

private theorem start : prod w 0 = 1 := rfl

private theorem neg (n : ℕ) : prod w (-(n : ℤ)) = backwards w n := by cases n <;> rfl

private theorem step (i : ℤ) : prod w (i+1) = prod w i * w i := by
  rcases i with n | n
  · rfl
  · rw [show Int.negSucc n + 1 = -(n : ℤ) by omega, neg]
    change backwards w n = backwards w (n+1) * w (Int.negSucc n)
    rw [backwards, show -(n : ℤ)-1 = Int.negSucc n by omega, inv_mul_cancel_right]

private theorem shift (hp : ∀ i : ℤ, w (i+N) = w i) (i : ℤ) :
    prod w (i+N) = prod w N * prod w i := by
  induction i using Int.induction_on with
  | zero => simp [start]
  | succ i ih =>
    rw [show (i : ℤ)+1+N = i+N+1 by omega, step, hp, ih, step, mul_assoc]
  | pred i ih =>
    apply mul_right_cancel (b := w (-(i : ℤ)-1))
    rw [mul_assoc (prod w (N : ℤ)), ← step, sub_add_cancel,
      ← hp (-(i : ℤ)-1), ← step, show -(i : ℤ)-1+N+1 = -(i : ℤ)+N by omega, ih]

private theorem coset (hN : 0 < N) {A : Subgroup G} {z : G} (h : z⁻¹ * w 0 ∈ A)
    (h' : ∀ i : ℕ, 0 < i → i < N → w i ∈ A) : z⁻¹ * prod w N ∈ A := by
  have aux (j : ℕ) (hj : j < N) : z⁻¹ * prod w (j+1) ∈ A := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, step, start, one_mul]
      exact h
    | succ j ih =>
      have hk : j < N := by omega
      rw [step, ← mul_assoc]
      exact A.mul_mem (ih hk) (h' _ (Nat.succ_pos _) hj)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have := aux j (by omega)
  rwa [hj, Nat.cast_succ]

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Cycle

/-! ## Periodic products with prescribed turns -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net Rotations.Cycle

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {A : Subgroup G} {p : I}
  {N D : ℕ} {u r : ℕ → G} {S : Set (I × I × I)}

/- The factor following mark i first crosses the model gap, then adjusts the frame at
the destination by the inverse of its prescribed rotation. -/
private structure Circuit (X : Net I) (A : Subgroup G) (p : I) (N D : ℕ) (u r : ℕ → G)
    (S : Set (I × I × I)) : Prop where
  pos : 0 < N
  iso : X.Isometric G
  ne : ∀ i, u i • p ≠ p
  bound : ∀ i, X.D p (u i • p) ≤ D
  gaps : ∀ i, X.cuts p (u i • p) ⊆ S
  colours : X.Palette A p (fun i => (u (tag N ((i : ℤ)-1)))⁻¹ • p) (fun i => u i • p) S N r

namespace Circuit

variable (C : Circuit X A p N D u r S)

private def factor (N : ℕ) (u r : ℕ → G) (i : ℤ) := u (tag N i) * (r (tag N (i+1)))⁻¹

private abbrev frame (N : ℕ) (u r : ℕ → G) := Cycle.prod (factor N u r)

private abbrev marker (N : ℕ) (u r : ℕ → G) := frame N u r N

private def point (N : ℕ) (u r : ℕ → G) (p : I) (i : ℤ) := frame N u r i • p

private theorem shift (i : ℤ) : point N u r p (i + N) = marker N u r • point N u r p i := by
  have he (j : ℤ) : factor N u r (j+N) = factor N u r j := by
    rw [factor, factor, period, show j+N+1 = j+1+N by omega, period]
  unfold point marker frame
  rw [Cycle.shift _ he, mul_smul]

include C

private theorem coset {z : G} (h : z⁻¹ * u 0 ∈ A) (ha : ∀ i : ℕ, 0 < i → u i ∈ A) :
    z⁻¹ * marker N u r ∈ A := by
  apply Cycle.coset (factor N u r) C.pos
  · rw [factor, ← mul_assoc, show tag N 0 = 0 by simp [tag]]
    exact A.mul_mem h (A.inv_mem (C.colours.mem _ (Cycle.lt C.pos _)))
  intro i hi hi'
  rw [factor, of_lt hi']
  exact A.mul_mem (ha i hi) (A.inv_mem (C.colours.mem _ (Cycle.lt C.pos _)))

private theorem after (i : ℤ) : point N u r p (i+1) = frame N u r i • u (tag N i) • p := by
  have h := C.colours.fix _ (Cycle.lt C.pos (i+1))
  have he : (r (tag N (i+1)))⁻¹ • p = p := by rw [inv_smul_eq_iff,h]
  rw [point, frame, Cycle.step, factor, mul_smul, mul_smul, he]

private theorem before (i : ℤ) : point N u r p (i-1) =
    frame N u r i • r (tag N i) • (u (tag N ((tag N i : ℤ)-1)))⁻¹ • p := by
  rw [Cycle.prev C.pos]
  have he : frame N u r i = frame N u r (i-1) * (u (tag N (i-1)) * (r (tag N i))⁻¹) := by
    simpa only [factor, sub_add_cancel] using Cycle.step (factor N u r) (i-1)
  rw [he, mul_smul, mul_smul, inv_smul_smul, smul_inv_smul]
  rfl

private theorem angle (i : ℤ) : ¬ X.Narrow (point N u r p i) (point N u r p (i-1))
    (point N u r p (i+1)) 12 := by
  rw [C.before, C.after, point, Narrow, angle_move C.iso]
  exact C.colours.wide _ (Cycle.lt C.pos _)

omit C in
private theorem normalize {g : G} {i : ℤ} {a b x y : I}
    (hi : X.Isometric G) (h : X.Match (frame N u r i • p) (frame N u r i • a)
      (frame N u r i • b) (g • x) (g • y)) :
    X.Match p a b ((frame N u r i)⁻¹ • g • x) ((frame N u r i)⁻¹ • g • y) := by
  simpa only [inv_smul_smul] using h.move hi (frame N u r i)⁻¹

private def spine (h : Circuit X A p N D u r S) : Spine X (marker N u r) where
  v := point N u r p
  N := N
  pos := h.pos
  period := shift
  D := D
  step := by
    intro i
    rw [h.after,point,h.iso]
    exact ⟨X.pos (h.ne _).symm, h.bound _⟩
  sharp := h.angle

private theorem gap (i j : ℤ) (g : G) (h1 : g • point N u r p j ≠ point N u r p i)
    (h2 : g • point N u r p (j + 1) ≠ point N u r p i) :
    ¬X.Match (point N u r p i) (point N u r p (i-1)) (point N u r p (i+1))
      (g • point N u r p j) (g • point N u r p (j+1)) := by
  intro h
  rw [C.before i, C.after i, point, point, C.after j] at h
  have hm := normalize C.iso h
  let v := (frame N u r i)⁻¹ * g * frame N u r j
  have hv : v • p ≠ p := by
    unfold v
    rw [mul_smul, mul_smul, Ne, inv_smul_eq_iff]
    exact h1
  have hv' : v • u (tag N j) • p ≠ p := by
    unfold v
    rw [mul_smul, mul_smul, Ne, inv_smul_eq_iff]
    rw [C.after j] at h2
    exact h2
  apply C.colours.avoid_gap C.iso (Cycle.lt C.pos i) (C.gaps (tag N j)) hv hv'
  simpa only [v, mul_smul] using hm

private theorem mark (i j : ℤ) (g : G) (h1 : g • point N u r p j = point N u r p i)
    (h : X.Match (point N u r p i) (point N u r p (i - 1)) (point N u r p (i + 1))
      (g • point N u r p (j - 1)) (g • point N u r p (j + 1))) : ∃ k : ℤ, i = j + k * N := by
  rw [C.before i, C.after i, point, C.before j, C.after j] at h
  have hm := normalize C.iso h
  let v := (frame N u r i)⁻¹ * g * frame N u r j
  have hv : v • p = p := by unfold v; rw [mul_smul, mul_smul, inv_smul_eq_iff]; exact h1
  apply Cycle.equal C.pos
  apply C.colours.unique C.iso (Cycle.lt C.pos i) (Cycle.lt C.pos j) hv
  simpa only [v, mul_smul] using hm

private theorem coded : C.spine.Coded := ⟨C.gap, C.mark⟩

end Circuit
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## The pair step in geometric stages -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net

variable {G H : Type} [Group H] [Group G] {f : H →* G} {z t : G} {A : Subgroup G}

private theorem Access.codes (E : Access f t A z) : E.Codes := by
  let p := E.C.c
  let X := E.C.X
  let u (i : ℕ) := if i = 0 then E.v else E.u
  let S := X.cuts p (E.u • p) ∪ X.cuts p (E.v • p)
  let D := max (X.D p (E.u • p)) (X.D p (E.v • p))
  have hu (i : ℕ) : u i • p ≠ p := by
    unfold u
    split
    · exact E.other
    · exact E.moves
  have hu' (i : ℕ) : (u i)⁻¹ • p ≠ p := by
    intro h
    rw [inv_smul_eq_iff] at h
    exact hu i h.symm
  have hs : S.Finite := (X.finite_cuts _ _).union (X.finite_cuts _ _)
  refine ⟨D, ?_⟩
  intro N hN
  let x (i : ℕ) := (u (Cycle.tag N ((i : ℤ) - 1)))⁻¹ • p
  let y (i : ℕ) := u i • p
  obtain ⟨r,hr⟩ := Net.palette (X := X) (x := x) (y := y) E.C.iso E.fine
    (fun _ => hu' _) hu E.infinite hs N
  have circuit : Circuit X A p N D u r S := by
    refine ⟨hN, E.C.iso, hu, ?_, ?_, hr⟩
    · intro i
      unfold u D
      split
      · exact le_max_right _ _
      · exact le_max_left _ _
    · intro i
      unfold u
      split
      · exact Set.subset_union_right
      · exact Set.subset_union_left
  have hc : z⁻¹ * Circuit.marker N u r ∈ A := by
    apply circuit.coset
    · simpa [u] using E.outside
    · intro i hi
      simpa [u,hi.ne'] using E.inside
  exact ⟨_, hc, circuit.spine, rfl, rfl, circuit.coded⟩

/-- If `H` has the minimum condition on subgroups and no involutions, it satisfies `Pairs H`. -/
public theorem pairs_of_minimum (hw : WellFoundedLT (Subgroup H)) (ho : NoInv H) : Pairs H :=
  pairs_of_codes hw ho (fun E => E.codes)

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
